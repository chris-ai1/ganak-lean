-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def exercise (n : Nat) (rs : Search.Rows) (seed : Nat) : IO Unit := do
  let some (q,left) := Reduce.closure rs budget | throw <| IO.userError s!"decline {seed}"
  unless left ≤ budget do throw <| IO.userError "over budget"
  let residual := match q with
    | none => [[]]
    | some (rows,t) => (t.toList.map (fun (v,b) => [if b then (v : Int) else -(v : Int)])) ++ rows
  verify n rs (Reduce.deduplicate residual) s!"reduce {seed}"

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let chain := max 1 (arg args 1 400)
  for seed in [:count] do
    let n := 2+seed%7
    exercise n (randomRows n seed) seed
  for x in ([1,-1,2,-2] : List Int) do
    for y in ([3,-3,4,-4] : List Int) do
      exercise 4 [[x,y],[-x,y],[x,-y],[-x,-y]] 0
      exercise 4 [[x,y],[-x,y],[x,-y]] 0
  let rows := [1] :: (List.range (chain-1)).map (fun v => [-(Int.ofNat (v+1)),Int.ofNat (v+2)])
  let some (some ([],t),_) := Reduce.closure rows budget | throw <| IO.userError "chain"
  unless t.size == chain do throw <| IO.userError "incomplete propagation"
  IO.println s!"Reduce passed {count} random formulas and chain length {chain}"
