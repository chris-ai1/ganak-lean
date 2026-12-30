-- SPDX-License-Identifier: MIT
import Direct.Search
namespace Direct.Preprocess
open Lean Search
structure Stats where
  units : Nat := 0
  aliases : Nat := 0
  subsumed : Nat := 0
  strengthened : Nat := 0
  failed : Nat := 0
  common : Nat := 0
  vivified : Nat := 0
  probes : Nat := 0
deriving Repr, Inhabited
structure Result where
  rows : Rows
  used : Nat := 0
  stats : Stats := {}
deriving Inhabited, Repr
abbrev Renaming := HashMap Int Int
abbrev Graph := HashMap Int (List Int)
def add (g : Graph) (x y : Int) : Graph := g.insert x (y :: g.findD x [])

/-- Iterative Kosaraju traversal of the binary implication graph.
Choose the lowest variable as representative, preserving signs. -/
def aliases (rows : Rows) : Option Renaming := do
  let mut g : Graph := {}
  let mut rev : Graph := {}
  let mut budget := 1
  for c in rows do
    if let [a,b] := c then
      g := add (add g (-a) b) (-b) a
      rev := add (add rev b (-a)) a (-b)
      budget := budget+6
  let mut seen : HashMap Int Unit := {}
  let mut order := []
  for (x,_) in g.toList ++ rev.toList do
    if seen.contains x then continue
    let mut stack := [(x,false)]
    for _ in [:budget] do
      let (v,exit) :: rest := stack | break
      stack := rest
      if exit then
        order := v :: order
      else if !seen.contains v then
        seen := seen.insert v ()
        stack := (v,true) :: stack
        for w in g.findD v [] do stack := (w,false) :: stack
    guard stack.isEmpty
  let mut out : Renaming := {}
  seen := {}
  for x in order do
    if seen.contains x then continue
    let mut queue := #[x]
    seen := seen.insert x ()
    let mut best := x
    for j in [:budget] do
      if j ≥ queue.size then break
      let v := queue[j]!
      if v.natAbs < best.natAbs then best := v
      for w in rev.findD v [] do
        if !seen.contains w then
          queue := queue.push w
          seen := seen.insert w ()
    for v in queue do
      guard (v != -best)
      if v != best then out := out.insert v best
  return out

def closure (rows : Rows) (assume : List Int) (fuel : Nat) :
    Option (Option (Rows × Trail) × Nat) := do
  let mut rs := (assume.map fun x => [x]) ++ rows
  let mut t : Trail := {}
  let mut left := fuel
  for _ in [:volume rs+2] do
    let cost := volume rs
    guard (cost ≤ left)
    left := left-cost
    let mut changed := false
    for c in rs do
      if c.isEmpty then return (none,left)
      if let [x] := c then
        if let some old := t.find? x.natAbs then
          if old != decide (x>0) then return (none,left)
        else
          t := t.insert x.natAbs (decide (x>0))
          changed := true
    if !changed then return (some (rs,t),left)
    rs := restrictRows rs t
  none

def unitsOf (t : Trail) : Rows :=
  t.toList.map fun (v,b) => [if b then (v:Int) else -(v:Int)]

def close (p : Result) (fuel : Nat) : Option Result := do
  let (q,left) ← closure p.rows [] (fuel-p.used)
  let some (rs,t) := q | return { p with rows := [[]], used := fuel-left }
  return ⟨unitsOf t ++ rs,fuel-left,{ p.stats with units := t.size }⟩

def subsume (p : Result) (fuel : Nat) : Result := Id.run do
  let sorted := (p.rows.foldl Array.push #[]).qsort (fun a b => a.length < b.length)
  let mut kept : Array (List Int) := #[]
  let mut st := p.stats
  let mut used := p.used
  for row in sorted do
    let mut cur := row
    let mut skip := false
    if used < fuel then
      for c in kept do
        let price := (c.length+1)*(cur.length+1)
        if used+price > fuel then
          used := fuel
          break
        used := used+price
        let diff := c.filter fun x => !cur.contains x
        if diff.isEmpty then
          skip := true
          st := { st with subsumed := st.subsumed+1 }
          break
        if let [x] := diff then
          if cur.contains (-x) then
            cur := cur.erase (-x)
            st := { st with strengthened := st.strengthened+1 }
    if !skip then kept := kept.push cur
  return ⟨kept.toList,used,st⟩

def probe (p : Result) (fuel : Nat) : Result := Id.run do
  let mut used := p.used
  let mut st := p.stats
  let mut known : Trail := {}
  let mut base := #[]
  for c in p.rows do
    if let [x] := c then
      let bit := decide (x>0)
      if let some prev := known.find? x.natAbs then
        if prev != bit then return ⟨[[]],used,st⟩
        continue
      known := known.insert x.natAbs bit
    base := base.push c
  let rows := base.toList
  let mut derived := []
  for (v,_) in (incidence rows).toList do
    if known.contains v then continue
    let x := (v:Int)
    let some (a,left) := closure rows [x] (fuel-used) | used := fuel; break
    let some (b,rest) := closure rows [-x] left | used := fuel; break
    used := fuel-rest
    st := { st with probes := st.probes+2 }
    match a,b with
    | none,none => return ⟨[[]],used,st⟩
    | none,_ =>
      known := known.insert v false
      derived := [-x] :: derived
      st := { st with failed := st.failed+1 }
    | _,none =>
      known := known.insert v true
      derived := [x] :: derived
      st := { st with failed := st.failed+1 }
    | some (_,u),some (_,w) =>
      for (j,bit) in u.toList do
        if w.find? j == some bit then
          if let some prev := known.find? j then
            if prev != bit then return ⟨[[]],used,st⟩
            continue
          known := known.insert j bit
          derived := [if bit then (j:Int) else -(j:Int)] :: derived
          st := { st with common := st.common+1 }
  return ⟨derived ++ rows,used,{ st with units := known.size }⟩

def vivify (p : Result) (fuel : Nat) : Result := Id.run do
  let mut used := p.used
  let mut st := p.stats
  let mut out := #[]
  for row in p.rows do
    let mut c := row
    if row.length ≥ 3 && row.length ≤ 12 && used < fuel then
      for x in row do
        let sub := c.erase x
        let some (ans,left) := closure p.rows (sub.map (-·)) (fuel-used) | used := fuel; break
        used := fuel-left
        if ans.isNone then
          c := sub
          st := { st with vivified := st.vivified+1 }
    out := out.push c
  return ⟨out.toList,used,st⟩

def run (n : Nat) (rows : Rows) (fuel : Nat) : Option Result := do
  guard (n < fuel)
  let mut p ← close { rows } fuel
  if p.rows == [[]] then return p
  let cap := min 250000 ((fuel-p.used)/6)
  if volume p.rows*5 < cap then
    let some rep := aliases p.rows | return { p with rows := [[]] }
    let links := rep.toList.map fun (x,y) => [-x,y]
    p := { p with rows := links ++ p.rows, used := p.used+5*volume p.rows, stats := { p.stats with aliases := rep.size/2 } }
  p := subsume p (p.used+cap)
  if n ≤ 4096 then p := probe p (p.used+cap)
  p := vivify p (p.used+cap)
  close p fuel
end Direct.Preprocess

