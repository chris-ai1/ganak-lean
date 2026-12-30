-- SPDX-License-Identifier: MIT
import Direct.Trail

/- Run 'lake env lean --run TestForget.lean' for a brief deterministic suite.
A numeric argument after the file name sets a minimum run length in seconds. -/
namespace TestForget
open Direct

def get {α : Type} (x : Option α) : IO α :=
  match x with
  | none => throw (IO.userError "unexpected decline")
  | some a => pure a

def check (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)

def aggressive : Schedule.Config :=
  { reduceEvery := 1, reduceTarget := 0, lowLbd := 1, tier2Lbd := 2 }

/-- Every row has exactly its two expected watch records, with the
correct binary target if applicable. Locks point to surviving clauses. -/
def consistent (db : Jump.State) : Bool := Id.run do
  let mut marks := Array.replicate db.clauses.size 0
  for i in [:db.watches.size] do
    for j in db.watches[i]! do
      let some c := db.clauses[j]? | return false
      if !Forget.long c.row then return false
      let bit := if Jump.slot c.a == i then 1 else if Jump.slot c.b == i then 2 else 0
      if bit == 0 || marks[j]! &&& bit != 0 then return false
      marks := marks.set! j (marks[j]! ||| bit)
  for i in [:db.binary.size] do
    for (x,j) in db.binary[i]! do
      let some c := db.clauses[j]? | return false
      if c.row != [c.a,c.b] then return false
      let bit := if Jump.slot c.a == i && c.b == x then 1
                 else if Jump.slot c.b == i && c.a == x then 2 else 0
      if bit == 0 || marks[j]! &&& bit != 0 then return false
      marks := marks.set! j (marks[j]! ||| bit)
  if !marks.all (· == 3) then return false
  for (j,_) in db.usage.toList do
    let some c := db.clauses[j]? | return false
    if !Forget.long c.row then return false
  for e in db.trail do
    if let some r := e.reason then
      if r.length > 1 && !db.clauses.any (fun c => c.row == r) then return false
  return true

def add (db : Jump.State) (r : Jump.Row) (lbd : Nat) : Jump.State :=
  Forget.record (Jump.attach db r) ⟨r,0,lbd⟩

def tierTest : IO Unit := do
  let rows := [[1,2,3,4],[1,2,3,-4],[-1],[-2],[5,6,7,8],[-5],[9,10]]
  let db ← get (Jump.setup 14 rows 1000000)
  -- The new rows are consequences of the originals. The binary duplicate
  -- is attached after a deletion candidate to force an offset change.
  let db := add db [9,10,11] 3
  let db := add db [1,2,3] 3
  let db := add db [9,10] 2
  let db := add db [9,10,12] 2
  let db := add db [9,10,13] 3
  let db := add db [9,10,14] 3
  let db ← get (Jump.propagate db)
  check (db.bad.isNone && db.values[3]! == 3 && consistent db) "initial watches"
  let pivot := db.clauses[2]!
  check (pivot.a != 5 && pivot.b != 5) "long watch failed to move"
  let i := db.clauses.size-2
  let usage := db.usage.insert i { lbd := 3, used := true, total := 1 }
  let db := { db with usage }
  let cfg := { aggressive with lowLbd := 2 }
  let first ← get (Forget.run db #[⟨[9,10,11],0,3⟩,⟨[1,2,3],0,3⟩] cfg 1 4)
  check (first.removed == 2 && first.locked == 1 && first.pool.size == 1) "tier selection"
  check (first.pool[0]!.clause == [1,2,3] && consistent first.db) "pool or watch remap"
  let kept := first.db.clauses[2]!
  check (kept.a == pivot.a && kept.b == pivot.b) "moved long watch reset"
  let second ← get (Forget.run first.db first.pool cfg 1 4)
  check (second.removed == 1 && second.locked == 1 && consistent second.db) "expired usage"
  check (second.db.clauses.any (fun c => c.row == [9,10,12])) "lost low LBD clause"
  let applied ← get (Jump.propagate (Jump.enqueue { second.db with level := 1 } (-9) none))
  check (applied.values[10]! == 10 && consistent applied) "remapped binary reason"
  check ((Forget.run { db with left := 0 } #[] cfg 1 4).isNone) "fuel exhaustion"
  check (Forget.target 10 1 3 == 20 && Forget.target 10 1 4 == 15 &&
         Forget.target 10 1 8 == 8 && Forget.target 10 1 32 == 4) "target thresholds"

def step (t : Trail.State) (x : Int) : IO Trail.State := do
  let (s,bad) ← get (Trail.settle (Trail.decide t x))
  check (!bad && consistent s.db) "unexpected directed conflict"
  return s

def forkTest (restart : Bool) : IO Unit := do
  let rows := [[-1,-2,-3,4],[-1,-2,-3,-4],[-5,-6,-7,8],[-5,-6,-7,-8]]
  let cfg := { aggressive with first := if restart then 1 else 64 }
  let mut t ← get (Trail.setupWith 8 rows 100000 cfg)
  for x in [1,2,3] do t ← step t x
  check (t.reductions == 1 && t.locked == 1 && t.db.usage.size == 1) "first asserting lock"
  check (t.restarts == restart.toNat) "restart schedule"
  t := Trail.undo t 0
  for x in [5,6,7] do t ← step t x
  check (t.reductions == 2 && t.removed == 1 && t.locked == 2) "released antecedent"
  check (t.pool.size == 1 && t.db.usage.size == 1) "retention metadata"
  check (t.db.values[7]! == -7 && t.db.level == 2) "asserting assignment lost"

/-- Compare the exact activity delta after a conflict with both kinds
of antecedent. The root literal of the long clause stays untouched. -/
def reasonTest : IO Unit := do
  for reason in [[-2,3],[-1,-2,3]] do
    let rows := [[1],reason,[-3,-4,5],[-3,-4,-5]]
    let s ← get (Trail.setup 5 rows 100000)
    let (a,_) ← get (Trail.settle s)
    let t ← step a 2
    let plain ← step t 4
    let enabled ← step { t with schedule := { t.schedule with bumpReason := true } } 4
    check (plain.pool[0]!.clause == [-4,-3]) "unexpected conflict cut"
    check (enabled.db.activity == plain.db.activity.modify 2 (·+t.bump)) "reason bump"
    check (enabled.db.values == plain.db.values && enabled.db.left < plain.db.left)
      "reason pass changed trail or omitted cost"
    check ((Jump.bumpReasons { t.db with left := 0 } plain.pool[0]! t.bump).isNone)
      "reason pass exceeded budget"

def cutoffTest : IO Unit := do
  let cfg := { aggressive with lowLbd := 2, updateLbdCutoff := true }
  let rows := [[-1,-2,-3,4],[-1,-2,-3,-4],[-5,-6,-7,8],[-5,-6,-7,-8]]
  let a ← get (Trail.setupWith 8 rows 100000 cfg)
  let mut t := { a with conflicts := 100000, nextRestart := 200000 }
  check (!Forget.raiseCutoff a.db cfg 100000) "early cutoff"
  check (!Forget.raiseCutoff a.db aggressive 100001) "cutoff enabled by default"
  let mut db := a.db
  for _ in [:49] do db := add db [1,2,3] 2
  check (Forget.raiseCutoff db cfg 100001) "49 low-LBD rows"
  check (!Forget.raiseCutoff (add db [1,2,3] 2) cfg 100001) "50 low-LBD rows"
  for x in [1,2,3] do t ← step t x
  check (t.cutoffRaised && t.pool[0]!.lbd == 3) "cutoff did not rise at reduction"
  t := Trail.undo t 0
  for x in [5,6,7] do t ← step t x
  check (t.cutoffRaised && t.removed == 0 && t.pool.size == 2) "raised cutoff lost row"

/-- One bit per assignment. Every learned row and every root assignment
must contain the entire input truth set, including after a rebuild. -/
structure Oracle where
  mask : Array Nat
  worlds : Nat

def truth (mask : Array Nat) (r : Jump.Row) : Nat :=
  r.foldl (fun s l => s ||| mask[Jump.slot l]!) 0

def oracle (n : Nat) (rows : List Jump.Row) : Oracle := Id.run do
  let all := 2^(2^n)-1
  let mut mask := #[0,0]
  for k in [:n] do
    let block := 2^(2^k)
    let pos := all / (block+1) * block
    mask := (mask.push pos).push (all ^^^ pos)
  let worlds := rows.foldl (fun w c => w &&& truth mask c) all
  return ⟨mask,worlds⟩

def Oracle.implies (o : Oracle) (c : Jump.Row) :=
  o.worlds &&& truth o.mask c == o.worlds

def Oracle.valid (o : Oracle) (t : Trail.State) : Bool :=
  t.pool.all (fun c => o.implies c.clause) &&
  t.db.trail.all (fun e => e.level != 0 || o.implies [e.lit]) &&
  t.db.usage.toList.all (fun (j,_) => o.implies t.db.clauses[j]!.row)

def roll (r : Nat) := (r * 48271) % 2147483647

/-- Generate clauses with distinct coordinates. Signs alternate
to vary how often the first decision ends in conflict. -/
def generate (seed n : Nat) : List Jump.Row := Id.run do
  let mut r := seed
  let mut rows := []
  for j in [:2*n+seed%(4*n)] do
    let mut vars := Array.range n
    let mut c := []
    for k in [:if j%7 == 0 then 4 else 3] do
      r := roll r
      let i := k+r%(n-k)
      vars := vars.swapIfInBounds i k
      let v := (vars[k]! : Int)+1
      c := (if r%17 < 8 then v else -v) :: c
    rows := c :: rows
  return rows

structure Stats where
  cases : Nat := 0
  checks : Nat := 0
  learned : Nat := 0
  removed : Nat := 0
  reductions : Nat := 0
  locked : Nat := 0
  restarts : Nat := 0
  jumps : Nat := 0
deriving Repr

def trial (seed : Nat) (stats : Stats) : IO Stats := do
  let n := 6 + seed%5
  let rows := generate seed n
  let o := oracle n rows
  let cfg := { aggressive with
    lowLbd := 1 + (seed/5)%2
    tier2Lbd := 2 + (seed/7)%4
    reduceEvery := 1 + (seed/11)%3
    reduceTarget := (seed/13)%3
    first := 2 + (seed/17)%6
    bumpReason := seed%2 == 0
    distill := if seed%3 == 0 then 10000 else 0
    updateLbdCutoff := true
    cap := 10 }
  let mut t ← get (Trail.setupWith n rows 1000000 cfg)
  let mut r := seed
  let mut acc := { stats with cases := stats.cases+1 }
  for _ in [:512] do
    let (a,bad) ← get (Trail.settle t)
    t := a
    acc := { acc with checks := acc.checks+1 }
    check (consistent t.db) "broken watch or reason"
    check (o.valid t) "learned clause or assignment not entailed"
    let x := Jump.choose t.db
    if bad || x == 0 then
      check (bad == (o.worlds == 0)) "oracle SAT mismatch"
      if !bad then
        check (rows.all (fun c => c.any (fun l => t.db.values[l.natAbs]! == l))) "invalid model"
      return { acc with learned := acc.learned+t.learned, removed := acc.removed+t.removed,
                        reductions := acc.reductions+t.reductions, locked := acc.locked+t.locked,
                        restarts := acc.restarts+t.restarts, jumps := acc.jumps+t.jumps }
    r := roll r
    t := Trail.decide t (if r%2 == 0 then x else -x)
  throw (IO.userError "step bound exceeded")

end TestForget

def main (args : List String) : IO Unit := do
  TestForget.reasonTest
  TestForget.cutoffTest
  TestForget.tierTest
  TestForget.forkTest false
  TestForget.forkTest true
  IO.println "directed reduction checks passed"
  let seconds ← match args with
    | [] => pure 0
    | [s] => TestForget.get s.toNat?
    | _ => throw (IO.userError "usage: TestForget.lean [seconds]")
  let start ← IO.monoMsNow
  let mut next := start+60000
  let mut stats : TestForget.Stats := {}
  let mut seed := 238
  repeat
    seed := TestForget.roll seed
    try
      stats ← TestForget.trial seed stats
    catch err =>
      throw (IO.userError s!"case {stats.cases}, seed {seed}: {err}")
    let now ← IO.monoMsNow
    if now ≥ next then
      IO.println s!"{(now-start)/1000}s {repr stats}"
      (← IO.getStdout).flush
      next := next+60000
    if stats.cases ≥ 256 && now ≥ start+1000*seconds then break
  IO.println s!"passed {repr stats}"
