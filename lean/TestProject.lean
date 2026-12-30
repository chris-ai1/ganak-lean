-- SPDX-License-Identifier: MIT
import Direct.Project
import Direct.Precheck

open Certify Direct Precheck Search

def main : IO Unit := do
  let fuel := 3000000000
  let samples : List Rows := [
    [],[[]],[[1],[-1]],[[1,2],[-1,3,4]],[[1,1,-1],[2,2,-3]],
    [[-1,2],[-2,3],[-3,4],[4,-5],[5,6,-3]],
    [[1,2,3],[1,-2,3],[1,2,-3],[1,-2,-3]],
    [[1,2,3],[2,-3,4],[-1,3,-4],[-1,-3,4],[4,-5],[6,-4]]]
  for rows in samples do
    for s in [:64] do
      let i := make 7 rows s
      check i (Project.run i fuel) s!"fixture {s} {rows}"
  for s in [:1024] do
    let i := make 7 (randomRows 7 (next s)) s
    check i (Project.run i fuel) s!"random {s}"
    if let some a := Project.run i (s%160) then check i (some a) s!"budget {s}"
  -- A single projection can have many extensions, and a projected bit
  -- absent from every clause still doubles the number of images.
  let sparse := { make 200 [[1,2]] 0 with proj := some [1,1,100], weights := none }
  let some a := Project.run sparse fuel | throw <| IO.userError "sparse decline"
  unless a.models == 3*2^198 && a.projections == 4 && a.numerator == ⟨4,0⟩ do
    throw <| IO.userError s!"sparse {repr a}"
  let mut chain : Rows := []
  for k in [1:128] do
    let x := Int.ofNat k
    chain := [x,-(x+1)] :: [-x,x+1] :: chain
  let eq := { make 128 chain 0 with proj := none, weights := none }
  let some b := Project.run eq fuel | throw <| IO.userError "chain decline"
  unless b.models == 2 && b.projections == 2 do throw <| IO.userError "chain"
  let wide := { make 14 [(List.range 14).map (fun v => Int.ofNat (v+1))] 0 with
    proj := none, weights := none }
  if (Project.run wide fuel).isSome then throw <| IO.userError "image cap"
  IO.println "Projected enumeration passed 1536 differential cases, sparse count, equality chain and image cap"
