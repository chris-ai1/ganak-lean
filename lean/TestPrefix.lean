-- SPDX-License-Identifier: MIT
import Direct.Prefix
import Direct.Precheck
open Certify Direct Direct.Precheck

private def plain (n : Nat) (rs : Search.Rows) : Input :=
  { make n rs 0 with proj := none, weights := none }

private def exercise (i : Input) (cfg : Prefix.Config := {}) : IO Prefix.Stats := do
  let some (a,s) := Prefix.count i budget cfg | throw <| IO.userError "unexpected decline"
  check i (some a) "prefix"
  unless s.used ≤ budget && s.queries == s.prefixes+1 && s.blocked ≤ cfg.maxBlocked do
    throw <| IO.userError s!"bad statistics {repr s}"
  return s

def main (args : List String) : IO Unit := do
  let formula := plain 8 [[1,2,3],[-1,4,5],[-1,6],[-1,7]]
  let cfg : Prefix.Config := { indicators := [1] }
  let s ← exercise formula cfg
  unless s.prefixes == 2 && s.blocked == 2 && s.hits == 1 do
    throw <| IO.userError s!"expected two relabeled cores {repr s}"
  for backend in [Prefix.Backend.joins,.diagram,.shared] do
    let t ← exercise formula { cfg with backend }
    unless t.dense+t.diagrams+t.searches == 1 && t.hits == 1 &&
        (if backend == .joins then t.dense else if backend == .diagram then t.diagrams else t.searches) == 1 do
      throw <| IO.userError s!"unexpected backend {repr t}"
  let nc ← exercise formula { cfg with cacheBytes := 0 }
  unless nc.hits == 0 do throw <| IO.userError "disabled cache"
  for c in [{ cfg with maxPrefixes := 1 }, { cfg with maxBlocked := 1 },
            { cfg with indicators := [1,1] }, { cfg with indicators := [0] },
            { cfg with indicators := [8] }] do
    unless (Prefix.count formula budget c).isNone do throw <| IO.userError "bad limit"
  -- Preserve the fixed search backend's exact exhaustion check. The
  -- portfolio can select a cheaper method when the allowance changes.
  let fixed := { cfg with backend := Prefix.Backend.shared }
  let st ← exercise formula fixed
  for f in [0,1,100,st.used-1] do
    unless (Prefix.count formula f fixed).isNone do throw <| IO.userError "incomplete partition"
  for f in [0,1,100] do
    unless (Prefix.count formula f cfg).isNone do throw <| IO.userError "incomplete portfolio"
  for f in [s.used-1,s.used,s.used+1] do
    if let some (a,t) := Prefix.count formula f cfg then
      check formula (some a) "adaptive residual budget"
      unless t.used ≤ f && t.queries == t.prefixes+1 && t.prefixes == 2 do
        throw <| IO.userError "incomplete adaptive partition"
      IO.println s!"allowance {f} spent {t.used} joins {t.dense} diagrams {t.diagrams} shared {t.searches}"
  let _ ← exercise { formula with proj := some [1,2,3,4,5,6,7,8] }
  for i in [{ formula with proj := some [1,2] }, make 4 [[1,2]] 1] do
    unless (Prefix.run i budget).isNone do throw <| IO.userError "unsupported input"
  let units ← exercise (plain 5 [[1],[-1,2],[-2,3]]) { indicators := [1,2,3] }
  unless units.prefixes == 1 && units.blocked == 0 && units.implied > 0 do
    throw <| IO.userError "unit propagation"
  let split ← exercise (plain 6 [[1,2],[3,4],[5,6]]) { probeFuel := 0 }
  unless split.attempts > split.prefixes && split.overlaps > 0 do
    throw <| IO.userError s!"expected deeper retries {repr split}"
  for rs in ([[],[[]],[[1],[-1]],[[1,2],[-1,2],[1,-2],[-1,-2]],
      [[1,1,2],[3,-3],[2,4]],gate 4 1 2 ++ gate 5 2 3 ++ gate 6 1 3] : List Search.Rows) do
    let _ ← exercise (plain 6 rs)
  -- Each pair has three satisfying patterns. With early counting disabled
  -- the full decision tree reaches non-unit blockers and root conflicts.
  let pairs := plain 10 [[1,2],[3,4],[5,6],[7,8],[9,10]]
  let full ← exercise pairs { probeFuel := 0 }
  unless full.prefixes == 243 && full.queries == 244 do
    throw <| IO.userError s!"partition closure {repr full}"
  let count := arg args 0 256
  let start := arg args 1 1
  for seed in [start:start+count] do
    let n := 2+seed%7
    let i := plain n (randomRows n seed)
    let _ ← exercise i
    let _ ← exercise i { probeFuel := seed%10 }
    for f in [100,500,2000] do
      if let some (a,t) := Prefix.count i f then
        unless t.used ≤ f do throw <| IO.userError "over budget"
        check i (some a) s!"prefix {seed} budget {f}"
  IO.println s!"Prefix passed directed cases and {count} random formulas"
