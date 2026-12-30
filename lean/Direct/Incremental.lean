-- SPDX-License-Identifier: MIT
import Direct.Run

/- Count many assumption cubes against one permanent clause database.
Assumptions are decisions, never added as clauses. Conflict analysis can
therefore retain learned rows across calls. A jump through an assumption
level replays the invalidated suffix before allowing any count to escape. -/
namespace Direct.Incremental
open Certify

structure Session where
  ctx : Shared.Context
  problem : Indexed.Problem
  vars : List Nat
  trail : Trail.State
  book : Shared.Book := {}
  denominator : Nat
  calls : Nat := 0
  replays : Nat := 0
  replaySaved : Nat := 0

def start (i : Input) (fuel : Nat) (o : Shared.Options := {}) : Option Session := do
  let (rows,left) ← Shared.prepare i fuel o
  let allowance := if o.ordering then min 2000000 (left/8) else 0
  let (ranks,scoring) := Shared.strategy i rows allowance o
  let cfg := (⟨i.shown,i.weights⟩ : Search.Config)
  let t ← Trail.setupWith i.vars rows (left-allowance) o.schedule
  let (t,_) ← Trail.settle t
  let denom := (i.weights.map fun w => w.total i.vars (inProj cfg.shown)).getD 1
  let cache : Cache.State := { maxEntries := o.entries, maxBytes := o.bytes }
  return { ctx := ⟨cfg,ranks,o.indexed,o.deferJump,scoring⟩
           problem := Indexed.prepare rows
           vars := (List.range i.vars).map (·+1)
           trail := t
           book := { cache }
           denominator := denom }

def answer (s : Session) (a : Search.Counts) : Answer :=
  let factor := (s.ctx.cfg.weights.map (·.scale)).getD Gauss.one
  ⟨a.full,a.visible,factor*a.mass,s.denominator⟩

def close (s : Session) (t : Trail.State) (b : Shared.Book) (a : Search.Counts)
    (replays fuel : Nat) (saved := 0) : Answer × Session :=
  let spent := fuel-t.db.left
  let b := { b with stats := { b.stats with used := b.stats.used+spent } }
  (answer s a,{ s with trail := Trail.undo t 0, book := b, replays, replaySaved := s.replaySaved+saved, calls := s.calls+1 })

def valid (s : Session) (ls : List Int) : Bool :=
  ls.all (fun x => x != 0 && x.natAbs < s.trail.db.values.size)

/-- Both visible and hidden coordinates can be pinned. Hidden pins change
which projections have a witness. They do not gain literal prices. -/
def ask (s : Session) (ls : List Int) (fuel : Nat) : Option (Answer × Session) := do
  guard (valid s ls && s.trail.db.level == 0)
  let mut t := { s.trail with db := { s.trail.db with left := fuel } }
  let mut b := s.book
  let mut retries := s.replays
  -- Like Counter::go_back_to, pop only frames above the landing level.
  -- Entry k is the suffix just before the decision at level k+1. Earlier
  -- pins are already fixed by retained decisions, their implications or
  -- permanent root units. Implied and duplicate pins open no new frame.
  let mut marks : Array (List Int × Nat) := #[]
  let mut pins := ls
  let mut pos := 0
  let mut saved := 0
  let size := ls.length
  for _ in [:fuel+1] do
    let charge := size-pos+1
    guard (t.db.left ≥ charge && marks.size == t.db.level)
    t := { t with db := { t.db with left := t.db.left-charge } }
    if t.rootUnsat then return close s t b Search.zero retries fuel saved
    let mut again := false
    for _ in [:size-pos] do
      let x :: rest := pins | none
      let old := t.db.values[x.natAbs]!
      if old == -x then return close s t b Search.zero retries fuel saved
      if old != x then marks := marks.push (pins,pos)
      pins := rest
      pos := pos+1
      if old == x then continue
      let level := t.db.level
      let (next,unsat) ← Trail.settle (Trail.decide t x)
      t := next
      if unsat then return close s t b Search.zero retries fuel saved
      if t.db.level ≤ level then
        again := true
        break
    if !again then
      let depth := min 1024 (2*s.vars.length+2)
      let r ← Shared.visit s.ctx depth s.problem s.vars t b 0
      if let some a := r.answer then return close s r.trail r.book a retries fuel saved
      t := r.trail
      b := r.book
    -- settle can cross several levels or restart at root. Use its
    -- final level, including when a search conflict crossed the cube.
    let some (suffix,index) := marks[t.db.level]? | none
    marks := marks.shrink t.db.level
    pins := suffix
    pos := index
    saved := saved+index
    retries := retries+1
  none

/-- Deletion-minimal failed assumptions. A single shared work allowance
covers the entire extraction. On exhaustion the caller retains its state. -/
def core (s : Session) (ls : List Int) (fuel : Nat) :
    Option (Option (List Int) × Session) := do
  let (a,t) ← ask s ls fuel
  if a.models != 0 then return (none,t)
  let mut state := t
  let mut kept := ls
  let mut j := 0
  for _ in ls do
    let trial := kept.eraseIdx j
    let (b,next) ← ask state trial state.trail.db.left
    state := next
    if b.models == 0 then kept := trial else j := j+1
  return (some kept,state)

def describe (s : Session) : String :=
  let b := s.book.close s.trail
  let stats := { b.stats with hits := b.cache.hits, evictions := b.cache.evictions }
  s!"calls {s.calls} replays {s.replays} skippedPins {s.replaySaved} entries {b.cache.table.size} {Shared.describe stats}"

end Direct.Incremental
