-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Inline
open Lean Certify Search

inductive Role
  | available
  | definition
  | use
deriving BEq, Inhabited

structure Gate where
  a : Int
  b : Int
  defs : List Nat
  use : Nat

def ternary {α : Type} : List α → Bool
  | [_,_,_] => true
  | _ => false

structure Measure where
  raw : Nat
  clauses : Nat
  literals : Nat

def measure (i : Input) (fuel : Nat) : Option Measure := do
  guard (i.vars ≤ 500000 && i.vars < fuel)
  let allowance := fuel/6
  let mut clauses := 0
  let mut literals := 0
  for c in i.cnf do
    clauses := clauses+1
    guard (clauses ≤ 1000000 && 1+clauses+literals ≤ allowance)
    for _ in c do
      literals := literals+1
      guard (literals ≤ 4000000 && 1+clauses+literals ≤ allowance)
  let mut raw := 1+clauses+literals
  if let some shown := i.proj then
    for v in shown do
      raw := raw+1
      guard (0 < v && v ≤ i.vars && raw ≤ allowance)
  guard (raw ≤ allowance)
  return ⟨raw,clauses,literals⟩

def candidate (cs : Array (List Int)) (roles : Array Role) (v : Nat)
    (ids : List Nat) (d positive : Nat) : Option Gate := do
  guard (roles[d]! == .available && ternary cs[d]!)
  let pivot ← cs[d]!.find? (fun x => x.natAbs == v)
  let [a,b] := cs[d]!.erase pivot | return ← none
  let t := -pivot
  guard (positive == if t > 0 then 3 else 1)
  let mut da := d
  let mut db := d
  let mut use := d
  for i in ids do
    if i == d then continue
    let row := cs[i]!
    if roles[i]! == .available && (row == [t,-a] || row == [-a,t]) then
      da := i
    else if roles[i]! == .available && (row == [t,-b] || row == [-b,t]) then
      db := i
    else
      guard (roles[i]! != .definition)
      use := i
  guard (da != d && db != d && use != d)
  return ⟨a,b,[d,da,db],use⟩

def clean (xs : List Int) : Option (List Int) := do
  let mut seen : HashMap Int Unit := {}
  let mut out := #[]
  for x in xs do
    guard (!seen.contains (-x))
    if !seen.contains x then
      seen := seen.insert x ()
      out := out.push x
  return out.toList

/-- Each replacement literal occurs once outside its definition. A row
shared by multiple uses is expanded in one pass. -/
def round (cfg : Config) (rows : Rows) : Rows × List Nat := Id.run do
  let cs := rows.foldl Array.push #[]
  let mut roles := Array.replicate cs.size Role.available
  let mut positive : HashMap Nat Nat := {}
  for c in rows do
    for x in c do
      if x > 0 then positive := positive.insert x.natAbs (positive.getD x.natAbs 0+1)
  let mut gates : HashMap Nat Gate := {}
  for (v,ids) in (incidence rows).toList do
    if ids.length != 4 then continue
    for d in ids do
      let some g := candidate cs roles v ids d (positive.getD v 0) | continue
      if inProj cfg.shown v then
        if !inProj cfg.shown g.a.natAbs || !inProj cfg.shown g.b.natAbs then continue
        if let some w := cfg.weights then
          if w.weights v true != w.weights v false then continue
      for j in g.defs do roles := roles.set! j .definition
      roles := roles.set! g.use .use
      gates := gates.insert v g
      break
  if gates.isEmpty then return (rows,[])
  let mut out := #[]
  for j in [:cs.size] do
    if roles[j]! == .definition then continue
    if roles[j]! == .available then
      out := out.push cs[j]!
      continue
    let mut xs := #[]
    for x in cs[j]! do
      match gates.get? x.natAbs with
      | none => xs := xs.push x
      | some g => xs := (xs.push g.a).push g.b
    if let some c := clean xs.toList then out := out.push c
  return (out.toList,gates.toList.map Prod.fst)

structure Plan where
  input : Input
  left : Nat
  removed : Nat
  rounds : Nat

def pack (i : Input) (rows : Rows) (gone : HashMap Nat Unit) : Input := Id.run do
  let mut ids := Array.replicate (i.vars+1) 0
  let mut shown := #[]
  let mut num : Array (Gauss × Gauss) := #[(.one,.one)]
  let mut den : Array Nat := #[1]
  let mut scale := (i.weights.map (·.scale)).getD Gauss.one
  let mut scaleDen := (i.weights.map (·.scaleDen)).getD 1
  let visible := i.shown
  let mut n := 0
  for v in [1:i.vars+1] do
    if gone.contains v then
      if inProj visible v then
        if let some w := i.weights then
          scale := scale*w.weights v true
          scaleDen := scaleDen*w.den.getD v 1
      continue
    n := n+1
    ids := ids.set! v n
    if inProj visible v then shown := shown.push n
    if let some w := i.weights then
      num := num.push (w.weights v true,w.weights v false)
      den := den.push (w.den.getD v 1)
  let cnf := rows.map fun r => r.map fun x => (⟨ids[x.natAbs]!,decide (x>0)⟩ : Lit)
  let proj := if shown.size == n then none else some shown.toList
  let weights := i.weights.map (fun _ => ({num,den,scale,scaleDen} : Weighting))
  return {vars := n,cnf,proj,weights}

def prepare (i : Input) (fuel : Nat) : Option Plan := do
  let m ← measure i fuel
  let cost := 6*m.raw+16*i.vars
  guard (cost < fuel)
  let mut rows ← normalize i
  let mut left := fuel-cost
  let mut gone : HashMap Nat Unit := {}
  let mut rounds := 0
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  for _ in [:32] do
    let price := 32*volume rows
    if price > left/2 then break
    left := left-price
    let (rs,vs) := round cfg rows
    if vs.isEmpty then break
    for v in vs do gone := gone.insert v ()
    rows := rs
    rounds := rounds+1
  guard (!gone.isEmpty)
  return ⟨pack i rows gone,left,gone.size,rounds⟩

def run (i : Input) (fuel : Nat) (solve : Input → Nat → Option Answer) : Option Answer := do
  let p ← prepare i fuel
  solve p.input p.left

end Direct.Inline
