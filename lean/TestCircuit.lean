-- SPDX-License-Identifier: MIT
import Direct.Circuit
import Direct.Precheck

open Direct Certify Search Precheck

def truth (bits : Nat) : Rows := Id.run do
  let mut rows := #[]
  for k in [:8] do
    let mut row : List Int := [if bits.testBit k then 4 else -4]
    for j in [:3] do
      let x : Int := j+1
      row := (if k.testBit j then -x else x) :: row
    rows := rows.push row
  return rows.toList

def main : IO Unit := do
  let fuel := 3000000000
  let mut accepted := 0
  for k in [:256] do
    for s in [:8] do
      let rows := truth k ++ [[-5,-4,2],[5,4],[5,-2]] ++ randomRows 5 (next (8*k+s))
      let i := make 6 rows (8*k+s)
      let a := Circuit.run i fuel
      -- Random extra definitions can form cycles, in which case decline is legal.
      if a.isSome then
        accepted := accepted+1
        check i a s!"table {k} seed {s}"
    let i := make 4 (truth k ++ [[4]]) k
    check i (Circuit.run i fuel) s!"pinned table {k}"
  let mux : Rows := [[-1,-2,4],[-1,2,-4],[1,-3,4],[1,3,-4]]
  let xor : Rows := [[1,2,-3],[-1,-2,-3],[1,-2,3],[-1,2,3]]
  let signed : Rows := [[-3,-1,2],[3,1],[3,-2]]
  for rows in [mux,xor,signed,signed ++ [[-3,-1,2,2],[1,-1],[3]],mux ++ [[4]]] do
    for s in [:64] do
      let i := make 6 rows s
      check i (Circuit.run i fuel) s!"gate {rows} seed {s}"
      if (Circuit.run i 1).isSome then throw <| IO.userError "fuel"
  let i := make 5 [[1,2,3],[-1,-3]] 2
  if (Circuit.run i fuel).isSome then throw <| IO.userError "partial gate"
  let wide : Rows := [17 :: (List.range 16).map (fun v => -(Int.ofNat (v+1)))] ++
    (List.range 16).map (fun v => [-17,(Int.ofNat (v+1))]) ++ [[-17]]
  let big := { make 100 wide 0 with weights := none, proj := none }
  let some a := Circuit.run big fuel | throw <| IO.userError "wide gate"
  unless a.models == 65535*2^83 && a.projections == a.models do
    throw <| IO.userError s!"multi-block count {repr a}"
  unless accepted ≥ 1536 do throw <| IO.userError s!"too many declines {accepted}/2048 counted"
  IO.println s!"Circuit differential tests passed, including {accepted}/2048 random cases counted"
