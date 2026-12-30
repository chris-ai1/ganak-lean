-- SPDX-License-Identifier: MIT
import Direct.Placement
import Direct.Precheck
open Direct Certify Precheck

def exclusion (xs : List Int) : Search.Rows := Id.run do
  let mut cs := []
  for x in xs do
    for y in xs do
      if x < y then cs := [-x,-y] :: cs
  return cs

def exactly (xs : List Int) := xs :: exclusion xs

def latin (n : Nat) (explicit : Bool) : Search.Rows := Id.run do
  let v := fun i j k => Int.ofNat (1+i*n*n+j*n+k)
  let mut rs := []
  for i in [:n] do
    for j in [:n] do
      let cells := (List.range n).map (fun k => v i j k)
      let row := (List.range n).map (fun k => v i k j)
      let col := (List.range n).map (fun k => v k i j)
      if explicit then rs := exactly cells ++ exactly row ++ exactly col ++ rs
      else rs := row :: col :: (exclusion cells ++ rs)
  return rs

def input (n : Nat) (rs : Search.Rows) : Input :=
  { make n rs 0 with weights := none, proj := none }

def main (args : List String) : IO Unit := do
  let count := arg args 0 500
  for s in [:count] do
    let n := 3+s%7
    let mut rs := exactly [1,2]
    let mut seed := next s
    for _ in [:s%7] do
      seed := next seed
      let scope := ((List.range n).filter (fun j => seed.testBit (j+7))).map (fun j => Int.ofNat (j+1))
      if scope.length ≥ 2 then rs := exactly scope ++ rs
    if s%3 == 0 then rs := [1] :: rs
    if s%4 == 0 then rs := [-2] :: rs
    let i := input n rs
    check i (Placement.run i budget) s!"random {s}"
  for explicit in [false,true] do
    for (n,z) in [(2,2),(3,12),(4,576)] do
      let rs := latin n explicit
      for (cs,want) in [(rs,z),([1] :: rs,z/n),([-1] :: rs,z-z/n),([1] :: [-1] :: rs,0)] do
        let i := input (n^3) cs
        let some a := Placement.run i budget | throw <| IO.userError s!"decline {n}"
        unless a.models == want do throw <| IO.userError s!"latin {n} {a.models} vs {want}"
  let i := input 9 (exactly [1,2,3] ++ exactly [4,5,6,7])
  check i (Placement.run i budget) "multiplicities"
  for j in [input 3 [[1,2,3],[-1,-2]],input 2 [[-1,2]],{i with proj := some []},make 3 (exactly [1,2,3]) 1] do
    unless (Placement.run j budget).isNone do throw <| IO.userError "unsupported input"
  unless (Placement.run i 1).isNone do throw <| IO.userError "budget"
  IO.println s!"Placement passed {count} random covers, Latin squares in two encodings and directed checks"
