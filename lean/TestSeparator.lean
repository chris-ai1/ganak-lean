-- SPDX-License-Identifier: MIT
import Direct.Separator
import Direct.Precheck

open Direct Certify Search Precheck

def main : IO Unit := do
  let fuel := 300000000
  let mut accepted := 0
  for s in [:360] do
    let i := make 7 (randomRows 7 (next s)) s
    check i (Separator.run i fuel) s!"separator seed {s}"
    -- Exercise the cut search even on inputs small enough for brute force.
    let a := (Separator.solve i fuel (1+s%4)).map Prod.fst
    if a.isSome then
      accepted := accepted+1
      check i a s!"small width {s}"
    if (Separator.run i 1).isSome then throw <| IO.userError "fuel"
  unless accepted > 100 do throw <| IO.userError "insufficient cut trials"
  -- Each of the four crossing clauses is wider than every private
  -- block. Include repeated literals, private contradictions and prices.
  for s in [:64] do
    let mut rs := (randomRows 3 s) ++ (randomRows 3 (next s)).map
      (fun c => c.map (fun x => if x < 0 then x-3 else x+3))
    for j in [:4] do
      let mut c := []
      for k in [:6] do
        let v := Int.ofNat (k+1)
        c := (if (next (s+31*j+k)).testBit 23 then v else -v) :: c
      rs := ((c.headD 1) :: c) :: rs
    let i := make 7 rs s
    check i ((Separator.solve i fuel 3).map Prod.fst) s!"four cuts {s}"
  let clauses : Rows := [[1,2],[-1,3],[1,2,2],[3,-1],[4,-4]]
  for s in [:32] do
    let i := { make 5 clauses s with proj := some [2,3,4,5] }
    let a := (Separator.solve i fuel 1).map Prod.fst
    check i a s!"incompatible witnesses {s}"
  -- Two boundaries force distinct choices of hidden bit 1. Only the image
  -- with all 36 visible variables false is impossible.
  let a := (List.range 18).map (fun v => Int.ofNat (v+2))
  let b := (List.range 18).map (fun v => Int.ofNat (v+20))
  let i := { make 37 [1::a,-1::b] 0 with proj := some ((List.range 36).map (·+2)) }
  let some (z,t) := Separator.count i fuel | throw <| IO.userError "wide decline"
  unless z.projections == 2^36-1 && z.models == 2*2^18*(2^18-1) &&
      z.numerator == ⟨z.projections,0⟩ && t.contains '=' do
    throw <| IO.userError s!"wide {repr z} {t}"
  let impossible := make 10 [[1,2],[3,4],[5,6],[7,8],[9,10]] 0
  if (Separator.solve impossible fuel 1).isSome then throw <| IO.userError "cut limit"
  check (make 0 [] 0) (Separator.run (make 0 [] 0) fuel) "empty"
  check (make 4 [[]] 3) (Separator.run (make 4 [[]] 3) fuel) "false"
  IO.println s!"separator 360 general, {accepted} tight, 64 forced families, 32 hidden collisions, {t}"
