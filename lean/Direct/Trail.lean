-- SPDX-License-Identifier: MIT
import Direct.Forget
import Direct.Distill

/- Shared decision and implication trail for exact counting. A failed
branch can change an ancestor's assignment. The counting driver discards
unfinished subtotals down to the returned level and counts there again.
No blocking clauses are added for previously visited models. -/
namespace Direct.Trail

structure State where
  db : Jump.State
  conflicts : Nat := 0
  jumps : Nat := 0
  learned : Nat := 0
  restarts : Nat := 0
  vivified : Nat := 0
  trimmed : Nat := 0
  reductions : Nat := 0
  removed : Nat := 0
  locked : Nat := 0
  recentDecisions : Nat := 0
  cutoffRaised : Bool := false
  original : List Jump.Row
  pool : Array Learn.Conflict := #[]
  schedule : Schedule.Config := {}
  history : Schedule.History := {}
  nextRestart : Nat := 64
  bump : Nat := 16
  valid : Bool := true
  rootUnsat : Bool := false

def setupWith (n : Nat) (rows : List (List Int)) (fuel : Nat) (cfg : Schedule.Config) :
    Option State := do
  let db ← Jump.setup n rows fuel
  return { db, original := rows, schedule := cfg, nextRestart := Schedule.interval cfg {} 0 }

def setup (n : Nat) (rows : List (List Int)) (fuel : Nat) : Option State :=
  setupWith n rows fuel {}

/-- Decisions are made at propagation fixpoints only. An invalid request
declines on the next settle, never producing a false conflict. -/
def decide (s : State) (lit : Int) : State :=
  let v := lit.natAbs
  if v == 0 || s.db.values.getD v 1 != 0 || s.db.bad.isSome ||
      s.db.cursor != s.db.trail.size || s.db.left == 0 then
    { s with valid := false }
  else
    let db := { s.db with level := s.db.level+1, left := s.db.left-1 }
    { s with db := Jump.enqueue db lit none, recentDecisions := s.recentDecisions+1 }

/-- Roll back decisions strictly above the requested level, keeping the
level's assignments, watches, activity and learned clauses. -/
def undo (s : State) (level : Nat) : State :=
  if level == s.db.level then s
  else if level > s.db.level || s.db.bad.isSome then { s with valid := false }
  else { s with db := Jump.backtrack s.db level }

/-- Rebuild the watch lists at level zero. Retain all established root
assignments even when their reasons have aged out of the learned pool.
Restart attempts are bounded separately from the interval. Exhausting
that allowance leaves the normal conflict and assertion loop active. -/
private def restart (s : State) : Option State := do
  let saved := Jump.backtrack s.db 0
  let units := saved.trail.toList.map (fun e => [e.lit])
  let cap := min s.schedule.distill (saved.left/16)
  let pass := Distill.run (saved.values.size-1) (units ++ s.original) s.pool cap
  let rows := units ++ pass.pool.toList.map (·.clause) ++ s.original
  let root ← Jump.setup (saved.values.size-1) rows (saved.left-pass.used)
  let db := { root with phase := saved.phase, activity := saved.activity, binaryStats := saved.binaryStats }
  let db := if s.schedule.reduceEvery == 0 then db else Forget.restore db pass.pool
  let history := s.history.reset
  let interval := Schedule.interval s.schedule history (s.restarts+1)
  return { s with
    db, history, pool := pass.pool
    vivified := s.vivified+pass.shortened
    trimmed := s.trimmed+pass.removed
    restarts := s.restarts+1
    nextRestart := s.conflicts+interval }

/-- Reduction runs after assertion so the new reason is already locked.
Counters track locked rows encountered across all reduction events. -/
private def reduceIfDue (s : State) (c : Learn.Conflict) : Option State := do
  let every := s.schedule.reduceEvery
  if every == 0 then return s
  let db := Forget.record s.db c
  if s.learned % every != 0 then return { s with db }
  -- A short interval and a zero retention target can repeatedly forget
  -- a clause just before its next use. After eight restarts let a small
  -- reserve accumulate before the next sweep. Skip no assertion.
  if s.restarts ≥ 8 && s.pool.size ≤ 16 then return { s with db }
  let cfg := { s.schedule with lowLbd := s.schedule.lowLbd+s.cutoffRaised.toNat }
  let cut ← Forget.run db s.pool cfg every s.recentDecisions
  let cutoffRaised := s.cutoffRaised || Forget.raiseCutoff cut.db cfg s.conflicts
  return { s with db := cut.db, pool := cut.pool, reductions := s.reductions+1,
                  removed := s.removed+cut.removed, locked := s.locked+cut.locked,
                  recentDecisions := 0, cutoffRaised }

/-- Return a stable shared trail and a root-UNSAT flag. Any propagation
or analysis failure returns none. Each non-root conflict strictly lowers
the decision level, including across restarts. -/
def settle (s : State) : Option (State × Bool) := do
  guard s.valid
  -- A jump can expose the same root conflict to several counting frames.
  if s.rootUnsat then return (s,true)
  let mut t := s
  for _ in [:s.db.level+1] do
    let db ← Jump.propagate t.db
    let some bad := db.bad | return ({ t with db },false)
    let conflicts := t.conflicts+1
    if db.level == 0 then return ({ t with db, conflicts, rootUnsat := true },true)
    let cost := 1 + db.trail.size + bad.length + t.pool.size
    guard (cost ≤ db.left)
    let raw ← Learn.analyze db.trail bad
    let charged := { db with left := db.left-cost }
    let (db,c) ← if t.schedule.binaryMinimize then Jump.minimizeBinary charged raw else some (charged,raw)
    let db ← if t.schedule.bumpReason then Jump.bumpReasons db c t.bump else pure db
    let mut next ← Jump.assertClause db c t.bump
    let mut bump := t.bump + 1 + t.bump/16
    if conflicts % 256 == 0 then
      next := { next with activity := next.activity.map (fun a => if a == 0 then 0 else 1+a/65536) }
      bump := 16
    let jumps := t.jumps + (if c.jump+1 < db.level then 1 else 0)
    let history := t.history.record c.lbd
    t := { t with db := next, history, conflicts, jumps, bump, learned := t.learned+1,
                   pool := Learn.retain t.pool c 2048 }
    t ← reduceIfDue t c
    if t.restarts < t.schedule.maxRestarts &&
        Schedule.due t.schedule history conflicts t.nextRestart then t ← restart t
  none

end Direct.Trail
