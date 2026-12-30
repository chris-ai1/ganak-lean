-- SPDX-License-Identifier: MIT
import Direct.Jump
import Direct.Schedule

/- Long learned clause reduction, following the three tiers in
Counter::reduce_db. Original rows, binary implications, low-LBD rows
and live antecedents never enter the deletion set. -/
namespace Direct.Forget
open Lean

abbrev Set := HashMap Jump.Row Unit

structure Batch where
  db : Jump.State
  pool : Array Learn.Conflict
  removed : Nat := 0
  locked : Nat := 0

/-- Conflict density raises the target for search phases with more
conflicts per decision. Fractions use the C++ integer truncation. -/
def target (base conflicts decisions : Nat) : Nat :=
  if 4*conflicts > decisions then 2*base
  else if 8*conflicts > decisions then 3*base/2
  else if 32*conflicts > decisions then 4*base/5
  else 2*base/5

/-- Counter::reduce_db raises the always-keep cutoff once, after a
reduction, if high-quality learned long clauses remain scarce. These
rows survive every reduction, so counting survivors is equivalent. -/
def raiseCutoff (db : Jump.State) (cfg : Schedule.Config) (conflicts : Nat) : Bool :=
  cfg.updateLbdCutoff && conflicts > 100000 &&
    db.usage.fold (fun n _ u => if u.lbd ≤ cfg.lowLbd then n+1 else n) 0 < 50

def long (c : Jump.Row) : Bool :=
  match c with
  | _ :: _ :: _ :: _ => true
  | _ => false

/-- Called immediately after attaching the asserting clause. -/
def record (db : Jump.State) (c : Learn.Conflict) : Jump.State :=
  if long c.clause then
    { db with usage := db.usage.insert (db.clauses.size-1) { lbd := c.lbd } }
  else db

/-- A restart calls Jump.setup with root units and the retained clauses
before any original nonunits. Restore the corresponding learned IDs.
A conflicting setup can never proceed to another reduction. -/
def restore (db : Jump.State) (pool : Array Learn.Conflict) : Jump.State := Id.run do
  if db.bad.isSome then return db
  let mut j := 0
  let mut usage := db.usage
  for c in pool do
    if long c.clause then usage := usage.insert j { lbd := c.lbd }
    if c.clause.length ≥ 2 then j := j+1
  return { db with usage }

/-- Reasons are immutable lists rather than offsets. Protect all copies
of an identical live reason, even when only one copy propagated it. -/
def antecedents (db : Jump.State) : Set := Id.run do
  let mut locked : Set := {}
  for e in db.trail do
    if let some c := e.reason then
      if long c then locked := locked.insert c ()
  return locked

abbrev Scores := Array (Nat × Jump.Usage)

def before (a b : Nat × Jump.Usage) : Bool :=
  let (i,u) := a
  let (j,v) := b
  if u.total != v.total then u.total > v.total
  else if u.lbd != v.lbd then u.lbd < v.lbd
  else i > j

/-- Among unused, unlocked long clauses, retain only the best tier-2
entries. Order by lifetime use, then LBD and recency. -/
def select (db : Jump.State) (cfg : Schedule.Config) (limit : Nat) :
    HashMap Nat Unit × Nat := Id.run do
  let locks := antecedents db
  let mut locked := 0
  let mut candidates : Scores := #[]
  let mut remove : HashMap Nat Unit := {}
  for (j,u) in db.usage.toList do
    if locks.contains db.clauses[j]!.row then
      locked := locked+1
      continue
    if u.used || u.lbd ≤ cfg.lowLbd then continue
    if u.lbd > cfg.tier2Lbd then remove := remove.insert j ()
    else candidates := candidates.push (j,u)
  if limit < candidates.size then
    let sorted := candidates.qsort before
    for k in [limit:sorted.size] do remove := remove.insert sorted[k]!.1 ()
  return (remove,locked)

/-- Re-index both kinds of watches without changing which literals are
watched. Reattaching the first two literals of each surviving row would
be invalid on a partially assigned trail. The order of surviving watches
is also preserved. -/
private def compact (db : Jump.State) (pool : Array Learn.Conflict)
    (remove : HashMap Nat Unit) (locked : Nat) : Batch := Id.run do
  let sentinel := db.clauses.size
  let mut ids := Array.replicate sentinel sentinel
  let mut kept := #[]
  let mut forgotten : Set := {}
  let mut usage : HashMap Nat Jump.Usage := {}
  for j in [:sentinel] do
    let c := db.clauses[j]!
    if remove.contains j then
      forgotten := forgotten.insert c.row ()
      continue
    let id := kept.size
    ids := ids.set! j id
    if let some u := db.usage.get? j then
      usage := usage.insert id { u with used := false }
    kept := kept.push c
  let watches := db.watches.map fun js => js.filterMap fun j =>
    if ids[j]! == sentinel then none else some ids[j]!
  let binary := db.binary.map fun js => js.map fun (x,j) => (x,ids[j]!)
  let pool := pool.filter fun c => !forgotten.contains c.clause
  let next := { db with clauses := kept, watches, binary, usage }
  return ⟨next,pool,remove.size,locked⟩

/-- Fuel pays for metadata scans and, if required, copying surviving
watch buckets. Exhaustion declines the attempt and never means UNSAT. -/
def run (db : Jump.State) (pool : Array Learn.Conflict) (cfg : Schedule.Config)
    (conflicts decisions : Nat) : Option Batch := do
  guard db.bad.isNone
  if db.usage.isEmpty then return { db, pool }
  let m := db.usage.size
  let cost := db.trail.size + m*(2+m.log2)
  guard (db.left ≥ cost)
  let db := { db with left := db.left-cost }
  let (remove,locked) := select db cfg (target cfg.reduceTarget conflicts decisions)
  if remove.isEmpty then
    let usage := db.usage.fold (fun acc j u =>
      acc.insert j { u with used := false }) ({} : HashMap Nat Jump.Usage)
    return { db := { db with usage }, pool, locked }
  let copy := db.watches.size + db.binary.size + 3*db.clauses.size + pool.size
  guard (db.left ≥ copy)
  return compact { db with left := db.left-copy } pool remove locked

end Direct.Forget
