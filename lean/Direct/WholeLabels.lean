-- SPDX-License-Identifier: MIT
import Direct.Placement

/- Compile exact-one networks into domains of complete label placements.
Cell and label names, ordering, and the number of occurrences of each
candidate are inferred from the certified scopes. -/
namespace Direct.WholeLabels
open Lean Certify Search Placement

structure Label where
  vars : List Nat
  scopes : Scopes
deriving Inhabited

structure Board where
  cells : Nat
  cell : Array Nat
  labels : Array Label
deriving Inhabited

abbrev Index := Array (List Nat)
def index (n : Nat) (cs : Scopes) : Index := Id.run do
  let mut ix := Array.replicate (n+1) []
  for j in [:cs.size] do
    for v in cs[j]! do ix := ix.set! v (j :: ix[v]!)
  return ix

/-- Connected components under all non-cell constraints identify labels.
Reject a partition when its residual constraints cannot identify all variables
or place two candidates for the same label in the same cell. -/
def identify (n : Nat) (cs : Scopes) (picked : List Nat) : Option Board := do
  let mut owner := Array.replicate (n+1) 0
  let mut marked := Array.replicate cs.size false
  let mut size := 0
  for j in picked do
    marked := marked.set! j true
    for v in cs[j]! do owner := owner.set! v size
    size := size + 1
  let ix := index n cs
  let mut seen := Array.replicate (n+1) false
  let mut labels := #[]
  for v in [1:n+1] do
    if seen[v]! then continue
    let mut vars := []
    let mut scopes := #[]
    let mut cells := 0
    let mut todo := [v]
    while !todo.isEmpty do
      let x := todo.head!
      todo := todo.tail!
      if seen[x]! then continue
      seen := seen.set! x true
      guard (!cells.testBit owner[x]!)
      cells := cells + 2^owner[x]!
      vars := x :: vars
      for j in ix[x]! do
        if marked[j]! then continue
        marked := marked.set! j true
        scopes := scopes.push cs[j]!
        todo := cs[j]! ++ todo
    guard (!scopes.isEmpty && scopes.size ≤ 64 && labels.size < 64)
    labels := labels.push (⟨vars,scopes⟩ : Label)
  guard (labels.size ≥ 2 && marked.all id)
  return ⟨size,owner,labels⟩

def recover (n : Nat) (cs : Scopes) (budget : Nat) : Option (Board × Nat × Nat) := do
  let mut distinct : HashMap (List Nat) Unit := {}
  let mut all : Scopes := #[]
  for c in cs do
    let key := (c.toArray.qsort (· < ·)).toList
    if !distinct.contains key then
      distinct := distinct.insert key ()
      all := all.push c
  let ix := index n all
  let mut masks := #[]
  let mut volumeCost := n
  for c in all do
    volumeCost := volumeCost + c.length
    masks := masks.push (c.foldl (fun u v => u + 2^(v-1)) 0)
  let mut todo : List (Nat × List Nat) := [(2^n-1,[])]
  let mut left := budget
  let mut attempts := 0
  for _ in [:8192] do
    let (remCells,path) :: rest := todo | return ← none
    todo := rest
    if remCells == 0 then
      let cost := 5*volumeCost
      guard (cost ≤ left)
      left := left-cost
      attempts := attempts+1
      if path.length ≥ 2 then
        if let some b := identify n all path then return (b,left,attempts)
      continue
    if path.length ≥ 256 then continue
    let candidates := ix[remCells.log2+1]!
    let cost := 1+(n/64+1)*candidates.length
    guard (cost ≤ left)
    left := left-cost
    for j in candidates do
      let m := masks[j]!
      if remCells &&& m == m then todo := (remCells ^^^ m,j :: path) :: todo
    guard (todo.length ≤ 8192)
  none

structure Domain where
  placements : Array (Nat × Counts)
deriving Inhabited

/-- Branch on one unmet scope at a time. Each solution has a unique
candidate in this scope. Units are imposed as additional singleton scopes
or as the removal of their candidate, preserving the original partition. -/
def enumerate (cfg : Config) (b : Board) (p : Family) (forced : HashMap Nat Unit)
    (l : Label) (budget : Nat) : Option (Domain × Nat × Nat) := do
  let mut masks := Array.replicate (b.cell.size) 0
  let mut scopes := l.scopes
  for v in l.vars do
    if forced.contains v then scopes := scopes.push [v]
  for j in [:scopes.size] do
    for v in scopes[j]! do masks := masks.set! v (masks[v]! + 2^j)
  let mut left := budget
  let mut nodes := 0
  let mut todo : List (Nat × Nat) := [(2^scopes.size-1,0)]
  let mut values := #[]
  while !todo.isEmpty do
    let (pending,taken) := todo.head!
    todo := todo.tail!
    nodes := nodes+1
    let cost := 1 + if pending == 0 then l.vars.length else scopes[pending.log2]!.length
    guard (cost ≤ left)
    left := left-cost
    if pending == 0 then
      let mut w := one
      for v in l.vars do w := product w (literal cfg v (taken.testBit b.cell[v]!))
      guard (values.size < 100000)
      values := values.push (taken,w)
    else
      for v in scopes[pending.log2]! do
        let hit := masks[v]!
        if !p.banned.contains v && pending &&& hit == hit then
          todo := (pending ^^^ hit,taken + 2^b.cell[v]!) :: todo
  return (⟨values⟩,left,nodes)

def combine (b : Board) (domains : Array Domain) (fuel : Nat) :
    Option (Counts × Nat × Nat × Nat) := do
  let mut left := fuel
  let mut table : HashMap Nat Counts := ({} : HashMap Nat Counts).insert 0 one
  let mut peak := 1
  let mut joins := 0
  for d in domains do
    let cost := table.size * (1+d.placements.size)
    guard (cost ≤ left)
    left := left-cost
    let mut next : HashMap Nat Counts := {}
    for (used,z) in table.toList do
      for (m,w) in d.placements do
        if used &&& m != 0 then continue
        joins := joins+1
        let mask := used ||| m
        next := next.insert mask (branches true (next.getD mask zero) (product z w))
        guard (next.size ≤ 100000)
    table := next
    peak := max peak table.size
    if table.size == 0 then break
  let a := table.getD (2^b.cells-1) zero
  return (a,left,peak,joins)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.vars ≥ 4 && i.vars ≤ 8192 && i.vars < fuel)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  for v in [1:i.vars+1] do guard (inProj cfg.shown v)
  let rows ← normalize i
  let setup := i.vars + 5*volume rows + rows.foldl (fun u c => u+c.length*c.length) 0
  guard (setup < fuel)
  -- An empty clause has no incidence edge. Never lose a contradiction
  -- when discovering components by walking the variable index.
  if rows.any List.isEmpty then return (⟨0,0,.zero,1⟩,"empty 1")
  let p ← Placement.certify rows
  guard (p.used.size == i.vars)
  let (b,rest,attempts) ← recover i.vars p.clauses (fuel-setup)
  let mut forced : HashMap Nat Unit := {}
  for c in p.units do forced := forced.insert c.head! ()
  let mut domains : Array Domain := #[]
  let mut left := rest
  let mut nodes := 0
  let mut total := 0
  for l in b.labels do
    let (d,k,m) ← enumerate cfg b p forced l left
    domains := domains.push d
    left := k
    nodes := nodes + m
    total := total+d.placements.size
    guard (total ≤ 400000)
    if d.placements.isEmpty then break
  domains := domains.qsort (fun a b => a.placements.size < b.placements.size)
  let (a,remaining,peak,joins) ← combine b domains left
  let ans : Answer := match i.weights with
    | none => ⟨a.full,a.visible,a.mass,1⟩
    | some w => ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
  return (ans,s!"cells {b.cells} labels {b.labels.size} attempts {attempts} nodes {nodes} placements {total} joins {joins} peak {peak} used {fuel-remaining}")

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.WholeLabels
