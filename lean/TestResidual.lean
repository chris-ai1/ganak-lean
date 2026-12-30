-- SPDX-License-Identifier: MIT
import Direct.Elimination
import Direct.Precheck
open Certify Direct Direct.Precheck

def clique (offset n : Nat) : Search.Rows := Id.run do
  let mut rows := #[]
  for x in [1:n+1] do
    for y in [1:x] do rows := rows.push [Int.ofNat (offset+x),Int.ofNat (offset+y)]
  return rows.toList

def main : IO Unit := do
  let fuel := 200000000
  for seed in [:48] do
    let n := 10+seed%3
    let wide := (List.range n).map fun j =>
      if (next seed).testBit j then Int.ofNat (j+1) else -Int.ofNat (j+1)
    let i := make n (wide :: randomRows n seed) seed
    unless (Tables.run i fuel).isNone do throw <| IO.userError "strict width"
    check i (Tables.extended i fuel) s!"signed wide clause {seed}"
  -- Eliminating a leaf creates a non-Boolean unary factor, then the
  -- clique exceeds the join limit. Include hidden and visible leaves.
  for seed in [:24] do
    let i := make 11 ([-11,1] :: clique 0 10) seed
    check i (Tables.extended i fuel) s!"clique {seed}"
  let two : Input := { make 21 (clique 0 10 ++ clique 10 10) 1 with weights := none }
  let some a := Tables.extended two fuel | throw <| IO.userError "components"
  unless same a ⟨242,242,⟨242,0⟩,1⟩ do throw <| IO.userError "product"
  let long : Input := { vars := 256, cnf := [(List.range 256).map fun j => ⟨j+1,j%2 == 1⟩] }
  let some b := Tables.extended long fuel | throw <| IO.userError "OR gates"
  let z := 2^256-1
  unless same b ⟨z,z,⟨z,0⟩,1⟩ do throw <| IO.userError "long clause"
  let projected := {long with proj := some ((List.range 255).map (·+1))}
  let some c := Tables.extended projected fuel | throw <| IO.userError "projected OR"
  unless same c ⟨z,2^255,⟨2^255,0⟩,1⟩ do throw <| IO.userError "hidden tail literal"
  let mut lo := 0
  let mut hi := fuel
  for _ in [:32] do
    if lo+1 ≥ hi then break
    let mid := (lo+hi)/2
    if (Tables.extended two mid).isSome then hi := mid else lo := mid
  unless hi == lo+1 && (Tables.extended two lo).isNone &&
      ((Tables.extended two hi).map (same a)).getD false do
    throw <| IO.userError "budget replay"
  IO.println s!"72 exhaustive residual comparisons, two components, 256-bit OR with and without projection, boundary {hi} passed"
