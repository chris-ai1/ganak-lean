-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Exercise assumption suffix restoration both while applying pins and
during the subsequent search. Run with lake env lean --run TestJumpReplay.lean. -/
namespace TestJumpReplay
open Direct Certify Incremental

def budget := 5000000

def check (ok : Bool) (msg : String) : IO Unit := do
  unless ok do throw (IO.userError msg)

def get {α : Type} (x : Option α) : IO α := do
  let some a := x | throw (IO.userError "unexpected decline")
  return a

def fixture : Input :=
  let rows : List (List Int) := [[-1,-3,4],[-1,-3,-4],[-1,5]]
  { vars := 5, proj := some [1,2,3,5]
    cnf := rows.map fun row => row.map fun x => ⟨x.natAbs,decide (x > 0)⟩ }

def run : IO Unit := do
  let s ← get (start fixture budget Shared.raw)
  for n in [1,2,16,128,2048] do
    -- 5 is implied at level 1. Repeated pins should not introduce levels.
    let pins : List Int := List.replicate n 1 ++ [5,2]
    let (a,t) ← get (ask s (pins ++ [3]) budget)
    check (a.models == 0 && t.replays == 1 && t.replaySaved == n+1 &&
      t.trail.jumps == 1 && t.trail.db.level == 0) "pin conflict checkpoint"
    let spent := budget-t.trail.db.left
    check ((ask s (pins ++ [3]) (spent-1)).isNone) "premature completion"
    let (_,u) ← get (ask s (pins ++ [3]) spent)
    check (u.trail.db.left == 0 && u.replaySaved == n+1) "fuel boundary"
    -- The search decision on 3 also jumps through 2 to the decision on 1.
    -- The tail must be restored before counting, or both signs of 2 survive.
    let (b,v) ← get (ask s pins budget)
    check (b.models == 2 && b.projections == 1 && v.replaySaved == n+1 &&
      v.replays == 1 && v.trail.db.level == 0) "search checkpoint"
    let (c,w) ← get (ask v [-1,-2,3] budget)
    check (c.models == 4 && c.projections == 2 && w.replaySaved == v.replaySaved)
      "stale checkpoint across queries"
    -- A restart removes level 1, so even the long repeated prefix must replay.
    let reset ← get (start fixture budget { Shared.raw with
      schedule := { first := 1, cap := 1, maxRestarts := 1 } })
    let (d,q) ← get (ask reset pins budget)
    check (d.models == 2 && d.projections == 1 && q.trail.restarts == 1 &&
      q.replaySaved == 0 && q.replays == 1) "restart crossed checkpoint"
    IO.println s!"{n} repeated pins, {t.replaySaved} pin checks avoided, {spent} work"

end TestJumpReplay

def main : IO Unit := TestJumpReplay.run
