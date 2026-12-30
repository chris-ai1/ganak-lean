-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let start := arg args 1 1
  let mut successes := 0
  for seed in [start:start+count] do
    let rs := ([[1,2],[-1,3],[4,5],[-4,6],[1,4]] : Search.Rows)
    let i := make 6 rs seed
    check i (Cut.run i budget Search.run) s!"bridge {seed}"
    let hidden := {i with proj := some [2,3,5,6]}
    check hidden (Cut.run hidden budget Search.run) s!"hidden witness {seed}"
    let n := 2+seed%7
    let random := make n (randomRows n seed) seed
    if let some a := Cut.run random budget Search.run then
      check random (some a) s!"random cut {seed}"
      successes := successes+1
  IO.println s!"Cut passed {2*count} structured and {successes} additional applicable cases"
