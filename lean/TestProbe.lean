-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def exercise (n : Nat) (rs : Search.Rows) (seed : Nat) : IO Unit := do
  for fuel in [0,64,1000,budget] do
    let r := Preprocess.probe {rows := rs} fuel
    verify n rs r.rows s!"probe {seed} at {fuel}"
    let roots := r.rows.filter (fun row => row.length == 1)
    unless roots.length == (Reduce.deduplicate roots).length && r.used ≤ fuel do
      throw <| IO.userError s!"duplicate units or excess work {seed}"

def main (args : List String) : IO Unit := do
  let count := arg args 0 128
  let rows := ([[1],[1],[-1,2],[-2,3],[4,5],[-4,5],[6,5],[-6,5]] : Search.Rows)
  exercise 6 rows 0
  exercise 2 [[1],[-1]] 1
  let r := Preprocess.probe {rows} budget
  unless r.rows.contains [1] && r.rows.contains [2] && r.rows.contains [3] &&
      r.rows.contains [5] do throw <| IO.userError "missing derived units"
  for seed in [:count] do
    let n := 2+seed%7
    exercise n (randomRows n seed) seed
  IO.println s!"Probe passed directed cases and {count} random formulas"
