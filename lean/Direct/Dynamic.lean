-- SPDX-License-Identifier: MIT
import Direct.Incremental
import Direct.CubeLedger

/- Runtime cube restarts. The frontier represents exactly the part of
the original search still owed. Replace one cube by complementary visible
children, or remove it and commit its complete count. No other operation
changes the union. In particular a restart can reorder this frontier
without installing blockers, changing the cache domain or pricing a
decision twice. See Counter::restart_due and restart_with_cubes. -/
namespace Direct.Dynamic
open Certify

inductive Trigger where
  | conflicts
  | decisions
  | components
deriving BEq, Repr, Inhabited

structure Config where
  trigger : Trigger := .decisions
  /-- Strict Luby cutoff, expressed directly in units of the trigger. -/
  first : Nat := 8
  maxRestarts : Nat := 128
  /-- At capacity finish a subtree atomically instead of losing a sibling. -/
  maxPending : Nat := 256
  /-- A conflict-only clock may never tick. Bound outer work even on
  such instances, then use the memoizing solver on the frontier. -/
  maxSplits : Nat := 4096
  ledger : Option CubeLedger.Config := none
  options : Shared.Options := { schedule := { policy := .luby, first := 16, reduceEvery := 64 } }

structure Stats where
  restarts : Nat := 0
  splits : Nat := 0
  completed : Nat := 0
  dead : Nat := 0
  replays : Nat := 0
  peakPending : Nat := 1
  rolledBack : Nat := 0
  /-- Number of restarts with a nonempty committed model set. -/
  carried : Nat := 0
  /-- Number of restarts retaining at least one resident learned row. -/
  warm : Nat := 0
  lookups : Nat := 0
  ledger : CubeLedger.Stats := {}
  generators : Nat := 0
  search : Shared.Stats := {}
deriving Repr, Inhabited

def describe (s : Stats) : String :=
  s!"cubeRestarts {s.restarts} cubeSplits {s.splits} completed {s.completed} dead {s.dead} replays {s.replays} peakPending {s.peakPending} rolledBack {s.rolledBack} carried {s.carried} warm {s.warm} lookups {s.lookups} generators {s.generators} {CubeLedger.describe s.ledger} {Shared.describe s.search}"

private def measure (cfg : Config) (b : Shared.Book) (t : Trail.State) : Nat :=
  match cfg.trigger with
  | .conflicts => b.stats.conflicts + t.conflicts
  | .decisions => b.stats.decisions
  | .components => b.cache.hits + b.cache.misses

private def charge (t : Trail.State) (cost : Nat) : Option Trail.State := do
  guard (cost ≤ t.db.left)
  return { t with db := { t.db with left := t.db.left-cost } }

private inductive Status where
  | ready
  | dead
  | retry

/-- The path records only actual decisions, one per level. A common
prefix may be left in place during DFS. Implied pins need no level. On
a backjump shrink the path and recheck the *same* outstanding cube,
since even an asserting conflict need not refute the entire cube. -/
private def seek (start : Trail.State) (path : Array Int) (pins : List Int) :
    Option (Trail.State × Array Int × Status) := do
  guard (start.db.level == path.size)
  let mut t ← charge start (pins.length+1)
  if t.rootUnsat then return (t,path,.dead)
  let mut xs := pins.reverse
  let mut kept := 0
  for x in path do
    let y :: ys := xs | break
    if y != x then break
    kept := kept+1
    xs := ys
  t := Trail.undo t kept
  let mut active := path.shrink kept
  for x in xs do
    let old := t.db.values[x.natAbs]!
    if old == -x then return (t,active,.dead)
    if old == x then continue
    let (next,unsat) ← Trail.settle (Trail.decide t x)
    t := next
    if unsat then return (t,#[],.dead)
    if t.db.level ≤ active.size then return (t,active.shrink t.db.level,.retry)
    active := active.push x
  return (t,active,.ready)

private inductive Step where
  | split (lit : Int)
  | done (a : Search.Counts)
  | retry

/-- Split only a connected residual with a visible pivot. Component
products and hidden witness unions stay atomic with respect to the
outer restart clock. Always count over the original scope so all prices
and free variables are included in each committed leaf. -/
private def advance (s : Incremental.Session) (start : Trail.State)
    (ledger : Shared.Book) (canSplit : Bool) (cost : Nat) :
    Option (Trail.State × Shared.Book × Step) := do
  let mut t := start
  let mut b := ledger
  if canSplit then
    t ← charge t cost
    let (p,fixed) := Shared.residual s.problem s.vars t
    let rows := p.rows
    guard (!rows.any List.isEmpty)
    let inc := Search.incidence rows
    if rows.isEmpty then return (t,b,.done (Search.outside s.ctx.cfg s.vars fixed inc))
    let parts := Indexed.components s.ctx.cfg p inc
    if let #[part] := parts then
      let x : Int := match s.ctx.scoring with
        | none => Shared.pick s.ctx part t
        | some cfg => Score.pick s.ctx.cfg part t s.ctx.ranks inc cfg
      if inProj s.ctx.cfg.shown x.natAbs then
        guard (x != 0 && t.db.values[x.natAbs]! == 0)
        let key := if s.ctx.indexed then Indexed.key p inc else Cache.pack rows
        let (memo,next) := b.read key
        b := next
        if let some a := memo then
          return (t,b,.done (Search.product (Search.outside s.ctx.cfg s.vars fixed inc) a))
        let stats := { b.stats with decisions := b.stats.decisions+1,
                                    peak := max (t.db.level+1) b.stats.peak }
        return (t,{ b with stats },.split x)
  let r ← Shared.visit s.ctx (min 1024 (2*s.vars.length+2)) s.problem s.vars t b 0
  let some a := r.answer |
    guard (r.trail.db.level < t.db.level)
    return (r.trail,r.book,.retry)
  guard (r.trail.db.level == t.db.level)
  return (r.trail,r.book,.done a)

def runWith (i : Input) (fuel : Nat) (cfg : Config := {}) : Option (Answer × Stats) := do
  -- Disabling cube splits must preserve the whole allowance for search.
  let cfg := if cfg.maxRestarts == 0 || cfg.maxSplits == 0 || cfg.maxPending ≤ 1 then
    { cfg with ledger := none } else cfg
  let s ← Incremental.start i fuel cfg.options
  let cost := i.vars + Search.volume s.problem.rows
  let (initial,remaining) := match cfg.ledger with
    | none => (({} : CubeLedger.Archive),s.trail.db.left)
    | some c => CubeLedger.init s.ctx.cfg i.vars s.problem.rows s.trail.db.left c
  let mut archive := initial
  let mut t := { s.trail with db := { s.trail.db with left := remaining } }
  let mut b := s.book
  let mut path := #[]
  -- Newest pin first, so siblings share their immutable parent list.
  let mut todo : List (List Int) := [[]]
  let mut pending := 1
  let mut total := Search.zero
  let mut info : Stats := {}
  let mut cutoff := cfg.first
  for _ in [:fuel+1] do
    if todo.isEmpty then
      guard (pending == 0 && info.completed+archive.stats.cut == info.splits+1+archive.stats.fragments)
      let stats := (b.close t).stats
      let search := { stats with hits := b.cache.hits, evictions := b.cache.evictions, used := fuel-t.db.left }
      return (Incremental.answer s total,{ info with search, lookups := b.cache.hits+b.cache.misses, ledger := archive.stats, generators := archive.generators.size })
    let now := measure cfg b t
    if info.restarts < cfg.maxRestarts && now > cutoff then
      t ← charge t (pending+t.db.level)
      info := { info with restarts := info.restarts+1, rolledBack := info.rolledBack+t.db.level,
                          carried := info.carried+(total.full != 0).toNat,
                          warm := info.warm+(!t.pool.isEmpty).toNat }
      cutoff := now + cfg.first * Schedule.luby info.restarts
      t := Trail.undo t 0
      path := #[]
      todo := todo.reverse
      if let some c := cfg.ledger then
        let env : CubeLedger.Environment := ⟨t.db,c,s.ctx.cfg,s.problem.rows,cfg.maxPending⟩
        let (ledger,frontier,amount,left) := CubeLedger.restart env archive todo total
        t := { t with db := { t.db with left } }
        archive := ledger
        todo := frontier
        pending := todo.length
        total := amount
        info := { info with peakPending := max info.peakPending pending }
        if todo.isEmpty then continue
    let pins :: rest := todo | none
    let (stable,active,status) ← seek t path pins
    t := stable
    path := active
    let expand := pending < cfg.maxPending && info.restarts < cfg.maxRestarts &&
      info.splits < cfg.maxSplits
    let (next,book,step) ← match status with
      | .dead => pure (t,b,Step.done Search.zero)
      | .retry => pure (t,b,Step.retry)
      | .ready => advance s t b expand cost
    t := next
    b := book
    match step with
    | .retry =>
      path := path.shrink t.db.level
      info := { info with replays := info.replays+1 }
    | .split x =>
      todo := (x :: pins) :: ((-x) :: pins) :: rest
      pending := pending+1
      info := { info with splits := info.splits+1, peakPending := max pending info.peakPending }
    | .done a =>
      todo := rest
      pending := pending-1
      if let some c := cfg.ledger then archive := CubeLedger.remember archive c pins a
      total := Search.branches true total a
      info := { info with completed := info.completed+1, dead := info.dead+(a.full == 0).toNat }
  none

def run (i : Input) (fuel : Nat) : Option Answer :=
  (runWith i fuel).map Prod.fst

def harvest (i : Input) (fuel : Nat) : Option Answer :=
  (runWith i fuel { first := 2, ledger := some {} }).map Prod.fst

end Direct.Dynamic
