-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Run with lake env lean --run TestIncremental.lean [seconds] [seed].
Use 'exhaustive' instead of numeric arguments to enumerate small inputs.
Every completed query is compared with all satisfying Boolean assignments
of the original input. A second solver gets the pins as permanent units.
Reset matches the CLI's convention of restoring the initial session. -/
namespace TestIncremental
open Direct Certify Incremental

abbrev Cube := List Int
def budget := 5000000

def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

def get {α : Type} (x : Option α) (label : String) : IO α :=
  match x with
  | none => throw (IO.userError s!"unexpected decline {label}")
  | some a => pure a

def clause (xs : Cube) : Clause := xs.map fun x => ⟨x.natAbs,decide (x > 0)⟩

def input (n : Nat) (rs : List Cube) : Input :=
  { vars := n, cnf := rs.map clause }

def same (a b : Answer) : Bool :=
  a.models == b.models && a.projections == b.projections &&
  a.denominator == b.denominator && a.numerator == b.numerator

def val (m v : Nat) : Bool := m.testBit (v-1)
def holds (m : Nat) (x : Int) := val m x.natAbs == decide (x > 0)

structure Oracle where
  i : Input
  worlds : List Nat

def oracle (i : Input) : Oracle :=
  ⟨i,(List.range (2^i.vars)).filter (fun m => i.cnf.eval (val m))⟩

def Oracle.live (o : Oracle) (xs : Cube) : Bool :=
  o.worlds.any (fun m => xs.all (holds m))

def Oracle.exact (o : Oracle) (xs : Cube) : Answer := Id.run do
  let shown := inProj o.i.shown
  let vs := ((List.range o.i.vars).map (·+1)).filter shown
  let mask := vs.foldl (fun p v => p+2^(v-1)) 0
  let mut seen : Std.HashMap Nat Unit := {}
  let mut full := 0
  let mut sum := Gauss.zero
  for m in o.worlds do
    if !xs.all (holds m) then continue
    full := full+1
    let idx := m &&& mask
    if seen.contains idx then continue
    seen := seen.insert idx ()
    let mut term := Gauss.one
    if let some w := o.i.weights then
      for v in vs do term := term * w.weights v (val m v)
    sum := sum + term
  match o.i.weights with
  | none => return ⟨full,seen.size,sum,1⟩
  | some w => return ⟨full,seen.size,w.scale*sum,w.total o.i.vars shown⟩

/-- Only globally valid assignments and clauses can outlive the cube. -/
def Oracle.clean (o : Oracle) (s : Session) : Bool :=
  let t := s.trail
  let db := t.db
  db.level == 0 && t.valid && db.trail.all (fun e => e.level == 0) &&
  (if t.rootUnsat then o.worlds.isEmpty else db.cursor == db.trail.size && db.bad.isNone) &&
  o.worlds.all (fun m =>
    db.values.all (fun x => x == 0 || holds m x) &&
    t.pool.all (fun c => c.clause.any (holds m)) &&
    db.clauses.all (fun c => c.row.any (holds m)))

def verify (o : Oracle) (s : Session) (xs : Cube) (fuel : Nat)
    (r : Answer × Session) : IO Unit := do
  let (a,t) := r
  check (same a (o.exact xs)) s!"oracle mismatch {xs}, budget {fuel}, models {a.models}"
  check (o.clean t) s!"unconditional state invalid after {xs}"
  check (t.calls == s.calls+1 && t.replays ≥ s.replays) "call accounting"
  check (t.trail.db.left < fuel &&
    t.book.stats.used+t.trail.db.left == s.book.stats.used+fuel) "fuel accounting"

def query (o : Oracle) (s : Session) (xs : Cube) : IO Session := do
  let r ← get (ask s xs budget) s!"query {xs}"
  verify o s xs budget r
  let i := { o.i with cnf := xs.map (fun x => clause [x]) ++ o.i.cnf }
  let (fresh,_) ← get (Shared.run i budget Shared.raw) "fresh count"
  check (same fresh r.1) s!"fresh solver disagreement {xs}"
  return r.2

def verifyCore (o : Oracle) (s : Session) (xs : Cube) (fuel : Nat)
    (r : Option Cube × Session) : IO Unit := do
  let (result,t) := r
  check (o.clean t && t.trail.db.left < fuel &&
    t.book.stats.used+t.trail.db.left == s.book.stats.used+fuel) "core state or budget"
  match result with
  | none => check (o.live xs && t.calls == s.calls+1) "incorrect SAT core"
  | some ys =>
    check (ys.all (xs.contains ·) && !o.live ys) "invalid failed subset"
    check (t.calls == s.calls+1+xs.length) "missing deletion check"
    for j in [:ys.length] do check (o.live (ys.eraseIdx j)) "nonminimal failed subset"

def checkedCore (o : Oracle) (s : Session) (xs : Cube) : IO Session := do
  let r ← get (core s xs budget) "core"
  verifyCore o s xs budget r
  return r.2

def directed : IO Unit := do
  let o := oracle (input 4 [[-1,-3,4],[-1,-3,-4]])
  let init ← get (start o.i budget Shared.raw) "directed start"
  let pins := [1,2,3]
  let after ← query o init pins
  check (after.replays == 1 && after.trail.jumps == 1 &&
    after.trail.pool[0]!.clause == [-3,-1]) "jump over intervening pin"
  let mut t := after
  for xs in [[1,2,-3],[-1,2,3],[3,1],[1,1,-2,3],[],[3,-3]] do
    t ← query o t xs
  t ← checkedCore o t [2,1,1,3,2]
  t ← checkedCore o t [1,-1,1]
  t ← checkedCore o t [1,2,-3]
  check (t.calls > 10 && init.calls == 0 && init.trail.pool.isEmpty) "session isolation"
  let again ← query o init pins
  let new ← get (start o.i budget Shared.raw) "cold solver"
  let cold ← query o new pins
  check (describe again == describe after && describe again == describe cold) "reset statistics"
  -- A failed decision becomes a permanent root unit. Later pins of either
  -- sign and the unconditioned query must all see the same implication.
  let p := oracle (input 3 [[-1,2],[-1,-2]])
  let initial ← get (start p.i budget Shared.raw) "forced flip"
  let s ← query p initial [1]
  check (s.replays == 1 && s.trail.db.values[1]! == -1) "forced root flip"
  let s ← query p s [-1,-1]
  let s ← query p s [1]
  let _ ← query p s []
  -- This time a search decision, rather than a pin, triggers a jump
  -- through both assumptions. A successful answer requires their replay.
  let p := oracle (input 4 [[-3,4],[-3,-4]])
  let initial ← get (start p.i budget Shared.raw) "search jump"
  let s ← query p initial [1,-2]
  check (s.replays == 1 && s.trail.jumps == 1 && s.trail.db.values[3]! == -3)
    "count failed to replay pins"
  let _ ← query p s [-1,2]
  let p := oracle (input 4 [[-3,4],[-3,-4],[3,4],[3,-4]])
  let initial ← get (start p.i budget Shared.raw) "global conflict"
  let s ← query p initial [1,-2]
  check s.trail.rootUnsat "global conflict did not persist"
  let s ← checkedCore p s [1,2]
  let _ ← query p s []
  for bad in [[0],[5],[-5],[1,-1,0]] do
    check ((ask t bad budget).isNone && (core t bad budget).isNone) "invalid pins"
  check ((start o.i 0).isNone) "start accepted zero fuel"
  -- Sweep through both replay and deletion-minimization boundaries. A
  -- decline has no successor session. Reuse the initial session explicitly.
  let used := budget-after.trail.db.left
  let c ← checkedCore o init pins
  let cost := budget-c.trail.db.left
  check (used < cost && (ask init pins (used-1)).isNone &&
    (core init pins (cost-1)).isNone) "accepted incomplete replay or incomplete core"
  for f in [:cost+2] do
    if let some r := ask init pins f then verify o init pins f r
    if let some r := core init pins f then verifyCore o init pins f r
  let retry ← query o init pins
  check (describe retry == describe after) "failed budget corrupted retry"

def advance (s : Nat) := (s*48271)%2147483647

def makeInput (seed : Nat) : Input := Id.run do
  let n := 5+seed%4
  let mut r := seed
  let mut rows : List Cube := []
  for j in [:n+seed%(4*n)] do
    let mut vars := Array.range n
    let mut row := []
    for k in [:if j%11 == 0 then 4 else 3] do
      r := advance r
      let i := k+r%(n-k)
      vars := vars.swapIfInBounds i k
      let v := (vars[k]! : Int)+1
      row := (if r.testBit 21 then v else -v) :: row
    rows := row :: rows
  if seed%3 == 0 then rows := [[-1,-3,4],[-1,-3,-4]] ++ rows
  if seed%11 == 0 then rows := [[-1,2],[-1,-2]] ++ rows
  let ids := Array.range (n+1)
  let prices := ids.map fun j =>
    let k := advance (seed+j)
    let hi : Gauss := ⟨(k%7 : Int)-3, ((k/17)%5 : Int)-2⟩
    let lo : Gauss := if k%4 == 0 then ⟨-hi.re,-hi.im⟩ else ⟨hi.im+1,hi.re-1⟩
    (hi,lo)
  let w : Weighting := { num := prices, den := ids.map (fun v => 2+v%5)
                         scale := ⟨-2,1⟩, scaleDen := 7 }
  let shown := match (seed/13)%5 with
    | 0 => none
    | 1 => some []
    | 2 => some [1,3,3]
    | _ => some (((List.range n).map (·+1)).filter (fun j => seed.testBit (j+7)))
  return { input n rows with proj := shown, weights := if seed%5 == 0 then none else some w }

def opts (seed : Nat) : Shared.Options :=
  match (seed/17)%5 with
  | 0 => {}
  | 1 => { Shared.raw with entries := 0 }
  | 2 => { Shared.raw with indexed := false, entries := 3, deferJump := true }
  | _ => { Shared.raw with
           deferJump := true
           schedule := { first := 1, cap := 4, reduceEvery := 1, lowLbd := 1,
                         reduceTarget := 0, bumpReason := true, distill := 10000 } }

def cube (n seed : Nat) : Cube := Id.run do
  let mut r := seed
  let mut xs := []
  for _ in [:1+seed%(n+1)] do
    r := advance r
    let v := (1+r%n : Nat)
    xs := (if r.testBit 20 then (v : Int) else -(v : Int)) :: xs
  return xs

structure Stats where
  cases : Nat := 0
  fresh : Nat := 0
  cores : Nat := 0
  declines : Nat := 0
  bounded : Nat := 0
  replays : Nat := 0
  restarts : Nat := 0
  learned : Nat := 0
  hits : Nat := 0
deriving Repr

def trial (seed : Nat) (stats : Stats) : IO Stats := do
  let o := oracle (makeInput seed)
  let init ← get (start o.i budget (opts seed)) "session"
  let mut t := init
  let mut r := seed
  let mut a := { stats with cases := stats.cases+1 }
  for j in [:10] do
    r := advance r
    let xs := match j with
      | 0 => [1,2,3]
      | 1 => [1,2,-3]
      | 2 => [-1,2,3]
      | 3 | 9 => []
      | _ => cube o.i.vars r
    let f := (r/13)%100
    match ask t xs f with
    | none => a := { a with declines := a.declines+1 }
    | some b =>
      verify o t xs f b
      a := { a with bounded := a.bounded+1 }
    t ← query o t xs
    a := { a with fresh := a.fresh+1 }
    if j%4 == 0 then
      match core t xs f with
      | none => a := { a with declines := a.declines+1 }
      | some b =>
        verifyCore o t xs f b
        a := { a with bounded := a.bounded+1 }
      t ← checkedCore o t xs
      a := { a with cores := a.cores+1 }
  let _ ← query o init []
  return { a with fresh := a.fresh+1, replays := a.replays+t.replays,
                  restarts := a.restarts+t.trail.restarts, learned := a.learned+t.trail.learned,
                  hits := a.hits+t.book.cache.hits }


def pickMask {α : Type} (xs : Array α) (mask : Nat) : List α := Id.run do
  let mut ys := []
  for h : i in [:xs.size] do
    if mask.testBit i then ys := xs[i] :: ys
  return ys

/-- Two variables cover all subsets of the eight unit/binary rows
and all pin subsets, including contradictions. Three variables cover
all 256 Boolean functions via their forbidden complete assignments,
all projections, and all 27 consistent cubes. -/
def exhaustive (n : Nat) : IO Unit := do
  let all : Array Cube := if n == 2 then
      #[[1],[-1],[2],[-2],[1,2],[-1,2],[1,-2],[-1,-2]]
    else #[[1,2,3],[-1,2,3],[1,-2,3],[-1,-2,3],[1,2,-3],[-1,2,-3],[1,-2,-3],[-1,-2,-3]]
  let w : Weighting :=
    { num := #[(.one,.one),(⟨1,2⟩,⟨-1,-2⟩),(⟨2,-3⟩,⟨0,0⟩),(⟨-2,1⟩,⟨3,4⟩)], den := #[1,5,7,3],
      scale := ⟨-4,2⟩, scaleDen := 3 }
  let mut calls := 0
  let mut replays := 0
  let mut checks := 0
  for i in [:256] do
    for p in [:2^n] do
      let proj := if n == 2 && p == 3 then none else
        some (pickMask ((Array.range n).map (·+1)) p)
      let o := oracle { input n (pickMask all i) with proj, weights := some w }
      let cfg := if n == 2 then Shared.raw else { Shared.raw with
        deferJump := p%2 == 0
        indexed := p%3 == 0
        schedule := { first := 1, cap := 4, reduceEvery := 1, lowLbd := 1,
                      reduceTarget := 0, bumpReason := true, distill := 10000 } }
      let init ← get (start o.i budget cfg) "small start"
      let mut s := init
      let count := if n == 2 then 16 else 27
      for j in [:count] do
        let bits := (i+j*13)%count
        let pins := if n == 2 then pickMask #[(1 : Int),-1,2,-2] bits else
          ([1,2,3] : List Nat).filterMap fun v =>
            match bits/3^(v-1)%3 with
            | 0 => none
            | 1 => some (v : Int)
            | _ => some (-(v : Int))
        let pins := if i%2 == 0 then pins else pins.reverse
        let pins := if j%3 == 0 then pins ++ pins.take 1 else pins
        try
          s ← query o s pins
          s ← checkedCore o s pins
          checks := checks+1
        catch err =>
          throw (IO.userError s!"formula {i}, pins {pins}, proj {proj}: {err}")
      calls := calls+s.calls
      replays := replays+s.replays
    if (i+1)%32 == 0 then
      IO.println s!"{i+1} formulas x{2^n} projections, {checks} pinned counts and cores, {calls} resident calls, {replays} replays"
      (← IO.getStdout).flush

end TestIncremental

def main (args : List String) : IO Unit := do
  if args == ["exhaustive"] then
    TestIncremental.exhaustive 2
    TestIncremental.exhaustive 3
    return
  let (seconds,seed) ← match args with
    | [] => pure (0,9023)
    | [a] => pure (← TestIncremental.get a.toNat? "duration",9023)
    | [a,b] => pure (← TestIncremental.get a.toNat? "duration",← TestIncremental.get b.toNat? "seed")
    | _ => throw (IO.userError "usage: TestIncremental.lean [seconds] [seed] | exhaustive")
  TestIncremental.directed
  IO.println "directed replay, reset, forced flip and budget checks passed"
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let mut next := start+60000
  let mut stats : TestIncremental.Stats := {}
  repeat
    let current := seed+stats.cases
    try
      stats ← TestIncremental.trial current stats
    catch err => throw (IO.userError s!"seed {current}: {err}")
    let now ← IO.monoMsNow
    if now ≥ next then
      IO.println s!"{(now-start)/1000}s {repr stats}"
      (← IO.getStdout).flush
      next := next+60000
    if stats.cases ≥ 24 && now ≥ start+1000*seconds then break
  IO.println s!"passed {repr stats}"

