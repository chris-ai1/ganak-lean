-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def exercise (i : Input) (seed : Nat) : IO Unit := do
  check i (Compact.run i budget Search.run) s!"compact {seed}"
  let some p := Compact.prepare i budget | throw <| IO.userError "plan declined"
  unless p.input.vars+p.aliases+p.fixed+p.definitions ≤ i.vars && p.left ≤ budget do
    throw <| IO.userError s!"invalid plan {seed}"

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let start := arg args 1 1
  for seed in [:16] do
    exercise (make 7 ([[1,2],[-1,-2],[3]] ++ gate 4 1 5 ++ [[6,7]]) seed) seed
    exercise (make 4 [[1,2],[1,-2],[-1,3],[-1,-3]] seed) seed
  for seed in [start:start+count] do
    let n := 2+seed%7
    exercise (make n (randomRows n seed) seed) seed
  IO.println s!"Compact passed directed cases and {count} random formulas"
