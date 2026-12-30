-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Placement
open Lean Certify Search

/-- A column is an exactly-one scope. Each Boolean variable gives one
placement covering every column it belongs to. Equal masks still represent
different named choices, so keep their multiplicities. -/
structure Cover where
  rows : Array (List (Nat × Nat))
  free : Nat
deriving Inhabited

abbrev Scopes := Array (List Nat)
abbrev Pairs := HashMap (Nat × Nat) Unit

/-- Disjoint exclusion cliques bound the number of true variables by b.
If every variable occurs d times in b*d positive clauses then all these
bounds are tight. Each clique and positive clause is exactly-one. -/
def capacity (vs : List Nat) (cs : Scopes) (pairs : Pairs) : Option Scopes := do
  let mut adj : HashMap Nat (List Nat) := {}
  for ((a,b),_) in pairs.toList do
    adj := adj.insert a (b :: adj.findD a [])
    adj := adj.insert b (a :: adj.findD b [])
  let mut degree : HashMap Nat Nat := {}
  for c in cs do
    for v in c do degree := degree.insert v (degree.findD v 0 + 1)
  let d := degree.findD (vs.headD 0) 0
  guard (d > 0 && vs.all (fun v => degree.findD v 0 == d))
  let mut seen : HashMap Nat Unit := {}
  let mut blocks := #[]
  for v in vs do
    if seen.contains v then continue
    let block := v :: adj.findD v []
    let size := block.length
    guard (size ≤ 64)
    for x in block do
      guard (!seen.contains x && (adj.findD x []).length+1 == size)
      seen := seen.insert x ()
      for y in block do guard (x == y || pairs.contains (min x y,max x y))
    blocks := blocks.push block
  guard (cs.size == d*blocks.size)
  return blocks ++ cs

structure Family where
  clauses : Scopes
  units : Scopes
  banned : HashMap Nat Unit
  used : HashMap Nat Unit

def certify (rs : Rows) : Option Family := do
  let mut clauses : Scopes := #[]
  let mut units : Scopes := #[]
  let mut pairs : Pairs := {}
  let mut used : HashMap Nat Unit := {}
  let mut banned : HashMap Nat Unit := {}
  for c in rs do
    for x in c do used := used.insert x.natAbs ()
    if let [x] := c then
      if x > 0 then units := units.push [x.natAbs]
      else banned := banned.insert x.natAbs ()
      continue
    if let [a,b] := c then
      if a < 0 && b < 0 then
        pairs := pairs.insert (min a.natAbs b.natAbs,max a.natAbs b.natAbs) ()
        continue
    guard (c.length ≤ 64 && c.all (· > 0))
    clauses := clauses.push (c.map Int.natAbs)
  guard (!clauses.isEmpty && clauses.size ≤ 2048)
  let mut needed : Pairs := {}
  for c in clauses do
    for x in c do
      for y in c do
        if x < y then needed := needed.insert (x,y) ()
  if pairs.size != needed.size || !needed.toList.all (fun e => pairs.contains e.1) then
    let vs := used.toList.map Prod.fst
    if let some exact := capacity vs clauses pairs then clauses := exact
    else
      -- Repeated positive rows can hide constant incidence degrees.
      -- CNF idempotence allows an independent capacity check on their set.
      let mut seen : HashMap (List Nat) Unit := {}
      let mut unique : Scopes := #[]
      for c in clauses do
        let key := (c.toArray.qsort (· < ·)).toList
        if !seen.contains key then
          unique := unique.push c
          seen := seen.insert key ()
      guard (unique.size < clauses.size)
      clauses ← capacity vs unique pairs
  return ⟨clauses, units, banned, used⟩

def decode (n : Nat) (rs : Rows) : Option Cover := do
  let ⟨cs,units,banned,used⟩ ← certify rs
  let clauses := cs ++ units
  guard (clauses.size ≤ 2048)
  let mut masks := mkArray (n+1) 0
  for j in [:clauses.size] do
    for x in clauses[j]! do masks := masks.set! x (masks[x]! + 2^j)
  let mut mult : HashMap Nat Nat := {}
  for (x,_) in used.toList do
    if banned.contains x then continue
    let mask := masks[x]!
    guard (mask != 0)
    mult := mult.insert mask (mult.findD mask 0 + 1)
  let mut rows := #[]
  for c in clauses do
    let mut group := []
    for x in c do
      if banned.contains x then continue
      let mask := masks[x]!
      if !group.any (fun e : Nat × Nat => e.1 == mask) then
        group := (mask,mult.findD mask 0) :: group
    rows := rows.push group
  return ⟨rows,n-used.size⟩

structure State where
  fuel : Nat
  cache : HashMap Nat Nat := {}
deriving Inhabited

/-- Algorithm X. A placement is legal exactly when all columns it covers
are still open. Branch once per distinct legal mask of a tightest column. -/
partial def solve (p : Cover) (remaining : Nat) (s : State) : Option (Nat × State) := do
  guard (s.fuel > 0)
  let mut st := { s with fuel := s.fuel-1 }
  if remaining == 0 then return (1,st)
  if let some z := st.cache.find? remaining then return (z,st)
  let mut best := 65
  let mut choices := []
  let mut pending := remaining
  while pending > 0 do
    let j := pending.log2
    pending := pending - 2^j
    let col := p.rows[j]!
    let cost := (1+col.length)*(1+j/64)
    guard (cost ≤ st.fuel)
    st := { st with fuel := st.fuel-cost }
    let legal := col.filter fun e => e.1 &&& remaining == e.1
    if legal.isEmpty then return (0,st)
    if legal.length < best then
      best := legal.length
      choices := legal
      if best == 1 then break
  let mut total := 0
  for (mask,mult) in choices do
    let (z,t) ← solve p (remaining ^^^ mask) st
    st := t
    total := total+mult*z
  if st.cache.size < 100000 then st := { st with cache := st.cache.insert remaining total }
  return (total,st)

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.weights.isNone && i.vars ≤ 8192 && i.vars < fuel)
  let shown := i.shown
  for v in [1:i.vars+1] do guard (inProj shown v)
  let rs ← normalize i
  let cost := i.vars + volume rs * 4 + rs.foldl (fun s c => s+c.length*c.length) 0
  guard (cost < fuel)
  let p ← decode i.vars rs
  let (z,_) ← solve p (2^p.rows.size-1) { fuel := fuel-cost }
  let total := z * 2^p.free
  return ⟨total,total,⟨total,0⟩,1⟩

end Direct.Placement
