-- SPDX-License-Identifier: MIT
import Direct.Transversal

namespace Direct.Learn
open Lean

/-- Assignments are in trail order. A reason is a whole unit-producing
clause, including the implied literal. Decisions have no reason. -/
structure Entry where
  lit : Int
  level : Nat
  reason : Option (List Int)
deriving Inhabited, Repr

/-- Literal zero in the list asserts after undoing assignments above
`jump`. Literal one, when present, witnesses that level. LBD counts
distinct decision levels in the minimized clause. -/
structure Conflict where
  clause : List Int
  jump : Nat
  lbd : Nat
deriving Inhabited, Repr

/-- A bounded variant of Counter::reduce_db. Preserve shorter clauses
at the same LBD, and make room for the fresh asserting clause. Reasons
are stored by value, so retirement cannot invalidate a trail entry. -/
def retain (db : Array Conflict) (fresh : Conflict) (limit : Nat) : Array Conflict := Id.run do
  if limit == 0 then return #[]
  if db.any (fun c => c.clause == fresh.clause) then return db
  if db.size < limit then return db.push fresh
  let sorted := db.qsort fun a b =>
    a.lbd < b.lbd || (a.lbd == b.lbd && a.clause.length < b.clause.length)
  return (sorted.extract 0 (3*limit/4)).push fresh

/-- Predecessor indices describe the implication graph in topological order.
A nonempty reason at level zero is required, even for an original unit. -/
private structure Graph where
  pred : Array (Option (List Nat))
  blocks : List (List Nat)
  cut : Array Bool

private def graph (trail : Array Entry) (bad : List Int) : Option Graph := do
  let mut idx : HashMap Int Nat := {}
  let mut pred := #[]
  let mut blocks := []
  let mut group := []
  let mut level := 0
  for i in [:trail.size] do
    let a := trail[i]!
    guard (a.lit != 0 && !idx.contains a.lit && !idx.contains (-a.lit))
    guard (a.level ≥ level)
    if a.level != level then
      if level != 0 then blocks := group :: blocks
      group := []
      level := a.level
    group := i :: group
    match a.reason with
    | none =>
      guard (level != 0)
      pred := pred.push none
    | some row =>
      guard (row.contains a.lit)
      let mut ps := []
      for x in row do
        if x == a.lit then continue
        let j ← idx.get? (-x)
        ps := j :: ps
      pred := pred.push (some ps)
    idx := idx.insert a.lit i
  if level != 0 then blocks := group :: blocks
  let mut cut := Array.replicate trail.size false
  for x in bad do
    let j ← idx.get? (-x)
    cut := cut.set! j true
  return ⟨pred,blocks,cut⟩

/-- Resolve the latest pending assignment against its antecedents until
one path remains. For secondary UIP shrinking, forbid any new lower-level
literal. A failed secondary attempt leaves the entire block unchanged. -/
private def collapse (trail : Array Entry) (pred : Array (Option (List Nat)))
    (cut : Array Bool) (block : List Nat) (count : Nat) (primary : Bool) :
    Option (Nat × List Nat) := do
  let mut extra : HashMap Nat Unit := {}
  let mut lower := []
  let mut pending := count
  for j in block do
    if !cut[j]! && !extra.contains j then continue
    if pending == 1 then return (j,lower)
    let some ps := pred[j]! | none
    pending := pending-1
    for p in ps do
      if cut[p]! || extra.contains p || trail[p]!.level == 0 then continue
      extra := extra.insert p ()
      if trail[p]!.level == trail[j]!.level then
        pending := pending+1
      else
        guard primary
        lower := p :: lower
  none

/-- Forward closure implements transitive reason minimization. A literal
can be omitted when earlier retained assignments already imply its value.
The sole asserting literal is always kept. Reverse trail order puts the
highest other decision level second, including after minimization. -/
private def minimize (trail : Array Entry) (pred : Array (Option (List Nat)))
    (cut : Array Bool) (uip : Nat) : Conflict := Id.run do
  let mut known := Array.replicate trail.size false
  let mut out := []
  let mut jump := 0
  let mut lbd := 0
  let mut previous := 0
  for i in [:uip+1] do
    let e := trail[i]!
    let implied := match pred[i]! with
      | none => false
      | some ps => ps.all (fun p => known[p]!)
    if i == uip || (cut[i]! && e.level != 0 && !implied) then
      out := (-e.lit) :: out
      if e.level != previous then lbd := lbd+1
      previous := e.level
      if i != uip then jump := e.level
    if implied || cut[i]! then known := known.set! i true
  return ⟨out,jump,lbd⟩

/-- Counter::create_uip_cl and minimize_uip_cl. The highest level in the
conflicting clause may be below the trail's last level. A root conflict
returns the empty clause. Malformed graphs and unexplained multiple
decisions needed for a primary cut decline. -/
def analyze (trail : Array Entry) (bad : List Int) : Option Conflict := do
  let g ← graph trail bad
  let mut cut := g.cut
  let mut uip := none
  for block in g.blocks do
    let touched := block.filter (fun j => cut[j]!)
    if touched.isEmpty then continue
    if touched.length == 1 then
      if uip.isNone then uip := some touched.head!
      continue
    match collapse trail g.pred cut block touched.length uip.isNone with
    | none => guard uip.isSome
    | some (j,lower) =>
      if uip.isNone then uip := some j
      for p in touched do cut := cut.set! p false
      cut := cut.set! j true
      for p in lower do cut := cut.set! p true
  let some j := uip | return ⟨[],0,0⟩
  return minimize trail g.pred cut j

end Direct.Learn
