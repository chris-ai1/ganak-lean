-- SPDX-License-Identifier: MIT
import Direct.Sweep
import Direct.Precheck
open Certify Direct Direct.Precheck

def main : IO Unit := do
  let fuel := 200000000
  for seed in [:256] do
    let n := 3+seed%7
    let rows := [[1,2,-3],[-3,1,2],[-1,3,2],[1,-1],[-2,-2,3]] ++ randomRows n seed
    let i := make n rows seed
    check i (Sweep.run i fuel) s!"grouped sweep {seed}"
  -- Forgetting x before the last hidden bit h would count the two
  -- witnesses for x=true separately in (x or h) and (y or not h).
  let overlap : Input := { make 3 [[1,3],[2,-3]] 1 with proj := some [1,2] }
  check overlap (Sweep.run overlap fuel) "overlapping projections"
  let n := 130
  let path : Input := { vars := n, cnf := (List.range (n-1)).map fun j =>
    [⟨j+1,true⟩,⟨j+2,true⟩] }
  let mut a := 1
  let mut b := 2
  for _ in [:n] do
    let z := a+b
    a := b
    b := z
  let some r := Sweep.run path fuel | throw <| IO.userError "path"
  unless same r ⟨a,a,⟨a,0⟩,1⟩ do throw <| IO.userError "path mismatch"
  let wide : Input := {vars := 19, cnf := [(List.range 19).map fun j => ⟨j+1,true⟩]}
  unless (Sweep.run wide fuel).isNone && (Sweep.run path 5).isNone do
    throw <| IO.userError "limits"
  check (make 5 [] 5) (Sweep.run (make 5 [] 5) fuel) "free"
  check (make 5 [[]] 3) (Sweep.run (make 5 [[]] 3) fuel) "contradiction"
  IO.println "256 grouped sweep comparisons, overlapping images, 130-variable path and limits passed"
