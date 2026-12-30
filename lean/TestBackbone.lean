-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def exercise (n : Nat) (rs : Search.Rows) (seed : Nat) : IO Unit := do
  let some r := Backbone.run n rs budget | throw <| IO.userError s!"decline {seed}"
  verify n rs r.rows s!"Backbone {seed}"
  for fuel in [0,5,50,500,5000] do
    if let some p := Backbone.run n rs fuel then
      unless p.used ≤ fuel do throw <| IO.userError "over budget"
      verify n rs p.rows s!"Backbone {seed} budget {fuel}"

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let start := arg args 1 1
  for rows in ([[],[[]],[[1],[-1]],[[1,2],[-1,2],[1,-2],[-1,-2]],
      [[-1,2],[-2,3],[-1,3],[1,3,4]],[[1,2,3],[-1,2],[-2,3],[4,-3]],
      [[-1,-2],[-1,-3],[2,3,4],[1,2],[1,-2]]] : List Search.Rows) do
    exercise 4 rows 0
  for seed in [start:start+count] do
    let n := 2+seed%7
    exercise n (randomRows n seed) seed
  IO.println s!"Backbone passed directed cases and {count} random formulas"
