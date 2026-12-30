-- SPDX-License-Identifier: MIT
import Direct.Trail

/- Run 'lake env lean --run TestTrail.lean' for a brief deterministic suite.
A numeric argument after the file name sets a minimum run length in seconds. -/
namespace TestTrail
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

def directed : IO Unit := do
  let seq := (List.range 15).map Schedule.luby
  check (seq == [1,1,2,1,1,2,4,1,1,2,1,1,2,4,8]) "Luby"
  let cfg : Schedule.Config := { policy := .luby, first := 2 }
  check (Schedule.interval cfg {} 2 == 5 && !Schedule.due cfg {} 4 5 &&
         Schedule.due cfg {} 5 5) "strict Luby cutoff"
  let hist : Schedule.History := { previous := 5, since := 3, fast := 130, slow := 100 }
  check (Schedule.interval { cfg with policy := .geometric } hist 1 == 8) "geometric"
  check (Schedule.due { cfg with policy := .dynamic } hist 3 100) "dynamic"
  let rows := [[-1,-3,4],[-1,-3,-4],[-1,5]]
  for limit in [0,1] do
    let mut t ← get (Trail.setupWith 5 rows 100000 { first := 1, maxRestarts := limit })
    for x in [1,2,3] do
      let (u,bad) ← get (Trail.settle (Trail.decide t x))
      check (!bad && consistent u.db) "unexpected directed conflict"
      t := u
    check (t.jumps == 1 && t.restarts == limit && t.learned == 1) "nonchronological jump"
    check (t.pool[0]!.clause == [-3,-1] && t.pool[0]!.lbd == 2 &&
           t.pool[0]!.jump == 1) "first UIP"
    if limit == 0 then
      check (t.db.values[3]! == -3 && t.db.values[5]! == 5 && t.db.level == 1)
        "lost implication on rollback"
      let (u,_) ← get (Trail.settle (Trail.decide t (-2)))
      t := Trail.undo u 1
      check (!t.db.phase[2]! && t.db.values[2]! == 0 && t.db.values[3]! == -3 &&
             t.db.values[5]! == 5) "undo/phase saving"
    else check (t.db.level == 0 && t.db.values[1]! == 0) "restart"
  let t ← get (Trail.setup 3 [[1],[-1,2],[-2,-1]] 1000)
  check ((Trail.settle (Trail.decide t 3)).isNone) "decision before propagation"
  let (t,bad) ← get (Trail.settle t)
  let (u,again) ← get (Trail.settle t)
  check (bad && again && t.conflicts == 1 && u.conflicts == 1 && t.db.left == u.db.left)
    "repeated root conflict"
  let t ← get (Trail.setup 2 [] 1000)
  for x in [0,-3,3] do
    check ((Trail.settle (Trail.decide t x)).isNone) "invalid lit"
  let chain := (List.range 127).map fun (j : Nat) => [-((j : Int)+1), ((j : Int)+2)]
  for x in [(1 : Int),-128] do
    let db ← get (Jump.setup 128 chain 10000)
    let a ← get (Jump.propagate (Jump.enqueue { db with level := 1 } x none))
    check (a.trail.size == 128 && consistent a && db.left-a.left == 127) "binary cost"
    check ((Jump.propagate (Jump.enqueue { db with level := 1, left := 126 } x none)).isNone)
      "binary exhaustion"

structure Stats where
  cases : Nat := 0
  steps : Nat := 0
  jumps : Nat := 0
  restarts : Nat := 0
  learned : Nat := 0
  undos : Nat := 0
deriving Repr

def trial (seed : Nat) (stats : Stats) : IO Stats := do
  let n := 5+seed%5
  let rows := generate seed n
  let o := oracle n rows
  let direct ← get (Jump.run n rows 1000000)
  check (direct.sat == (o.worlds != 0) && direct.learned.all o.implies) "Jump.run"
  let policies := #[Schedule.Policy.linear,.luby,.geometric,.dynamic]
  let cfg : Schedule.Config := {
    policy := policies[seed%4]!, first := 1+seed%4, cap := 1+seed%10,
    maxRestarts := (seed/7)%10 }
  let mut t ← get (Trail.setupWith n rows 1000000 cfg)
  let mut r := seed
  let mut acc := { stats with cases := stats.cases+1 }
  for _ in [:512] do
    let (a,bad) ← get (Trail.settle t)
    t := a
    acc := { acc with steps := acc.steps+1 }
    check (consistent t.db && o.valid t && t.restarts ≤ cfg.maxRestarts) "trail invariant"
    let x := Jump.choose t.db
    if bad || x == 0 then
      check (bad == (o.worlds == 0)) "oracle SAT mismatch"
      if !bad then
        check (rows.all (fun c => c.any (fun l => t.db.values[l.natAbs]! == l))) "invalid model"
      return { acc with learned := acc.learned+t.learned, jumps := acc.jumps+t.jumps,
                        restarts := acc.restarts+t.restarts }
    r := roll r
    if r%7 == 0 && t.db.level > 0 then
      let target := r%t.db.level
      let expected := t.db.trail.filter (fun e => e.level ≤ target)
      t := Trail.undo t target
      check (t.db.trail.map (·.lit) == expected.map (·.lit) && consistent t.db) "undo"
      acc := { acc with undos := acc.undos+1 }
    else
      t := Trail.decide t (if r%2 == 0 then x else -x)
  throw (IO.userError "step bound exceeded")

end TestTrail

def main (args : List String) : IO Unit := do
  TestTrail.directed
  IO.println "directed checks passed"
  let seconds ← match args with
    | [] => pure 0
    | [s] => TestTrail.get s.toNat?
    | _ => throw (IO.userError "usage: TestTrail.lean [seconds]")
  let start ← IO.monoMsNow
  let mut next := start+60000
  let mut stats : TestTrail.Stats := {}
  let mut seed := 889
  repeat
    seed := TestTrail.roll seed
    try
      stats ← TestTrail.trial seed stats
    catch err =>
      throw (IO.userError s!"case {stats.cases}, seed {seed}: {err}")
    let now ← IO.monoMsNow
    if now ≥ next then
      IO.println s!"{(now-start)/1000}s {repr stats}"
      (← IO.getStdout).flush
      next := next+60000
    if stats.cases ≥ 256 && now ≥ start+1000*seconds then break
  IO.println s!"passed {repr stats}"
