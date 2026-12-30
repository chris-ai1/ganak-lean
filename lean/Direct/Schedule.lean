-- SPDX-License-Identifier: MIT

/- Conflict-driven restart policies for the counting trail. Luby uses
the zero-based indexing and strict cutoff of Counter::restart_due (7).
The other schedules are deterministic options for Lean counting. -/
namespace Direct.Schedule

inductive Policy where
  | linear
  | luby
  | geometric
  | dynamic
deriving BEq, Repr, Inhabited

structure Config where
  policy : Policy := .linear
  first : Nat := 64
  cap : Nat := 1024
  /-- Maximum restarts of one resident trail. Zero disables restarts. -/
  maxRestarts : Nat := 128
  /-- Zero keeps restart-only database reclamation. Otherwise reduce
  after each group of this many learned clauses. -/
  reduceEvery : Nat := 0
  reduceTarget : Nat := 256
  lowLbd : Nat := 2
  tier2Lbd : Nat := 6
  distill : Nat := 0
  binaryMinimize : Bool := true
  bumpReason : Bool := false
  updateLbdCutoff : Bool := false
deriving Repr, Inhabited

/-- All schedules enforce a hard rebuild interval, even when the last
several conflicts have unusually low literal block distance. -/
def Config.limit (c : Config) := min 4096 (max 1 c.cap)

/-- Zero-based Luby sequence, with the same finite subblocks as C++. -/
def luby (index : Nat) : Nat := Id.run do
  let mut x := index
  let mut p := 2 ^ (x+1).log2
  for _ in [:(x+1).log2+1] do
    if x == 2*p-2 then return p
    if x ≥ p-1 then x := x-(p-1)
    p := p/2
  return 1

structure History where
  since : Nat := 0
  fast : Nat := 0
  slow : Nat := 0
  previous : Nat := 0
deriving Repr, Inhabited

/-- EWMAs in units of 1/256 LBD. Keep both histories across restarts. -/
def History.record (h : History) (lbd : Nat) : History :=
  let v := 256 * max 1 lbd
  let fast := if h.fast == 0 then v else (7*h.fast+v+4)/8
  let slow := if h.slow == 0 then v else (63*h.slow+v+32)/64
  { h with since := h.since+1, fast, slow }

def History.reset (h : History) : History :=
  { h with previous := h.since, since := 0 }

/-- Use the preceding interval for geometric growth, avoiding large
powers. The dynamic policy may fire early if recent LBD rises by 25%. -/
def interval (c : Config) (h : History) (restarts : Nat) : Nat :=
  let base := max 1 c.first
  min c.limit <| match c.policy with
  | .linear => base*(restarts+1)
  | .luby => base*luby restarts+1
  | .geometric => if h.previous == 0 then base else (3*h.previous+1)/2
  | .dynamic => c.limit

def due (c : Config) (h : History) (conflicts next : Nat) : Bool :=
  conflicts ≥ next || h.since ≥ c.limit ||
    (c.policy == .dynamic && h.since ≥ max 1 c.first && 4*h.fast > 5*h.slow)

end Direct.Schedule
