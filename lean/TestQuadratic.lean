-- SPDX-License-Identifier: MIT
import Direct.Quadratic
import Direct.Precheck

open Direct Certify Search Precheck

def productRows (a b z : Int) : Rows := [[z,-a,-b],[-z,a],[-z,b]]
def parityRows (a b z : Int) : Rows := [[a,b,-z],[-a,-b,-z],[-a,b,z],[a,-b,z]]

def dotRows (m : Nat) (bit : Bool) : Rows := Id.run do
  let mut rs := []
  for j in [1:m+1] do
    rs := productRows (2*j-1 : Nat) (2*j : Nat) (2*m+j : Nat) ++ rs
  let mut a := 2*m+1
  for j in [2:m+1] do
    let out := 3*m+j-1
    rs := parityRows a (2*m+j : Nat) out ++ rs
    a := out
  return [if bit then (a : Int) else -(a : Int)] :: rs

def main : IO Unit := do
  let fuel := 300000000
  let monos := (List.range 16).filter Quadratic.quadratic
  for k in [:2^monos.length] do
    let p := ((Array.range monos.length).filter (fun j => k.testBit j)).toList.map (fun j => monos[j]!)
    let mut z : Int := 0
    for bits in [:16] do
      let odd := p.foldl (fun b m => if bits &&& m == m then !b else b) false
      z := if odd then z-1 else z+1
    let got := Quadratic.walsh (Quadratic.form 4 p)
    unless z == got do throw <| IO.userError s!"Walsh {p} {got} expected {z}"
  for m in [1,2,3,24,64] do
    for b in [true,false] do
      let i := {make (4*m-1) (dotRows m b) 0 with proj := none}
      let some (a,t) := Quadratic.count i fuel | throw <| IO.userError s!"dot decline {m}"
      let n := if b then 2^(2*m-1)-2^(m-1) else 2^(2*m-1)+2^(m-1)
      unless a.models == n && a.projections == n && a.numerator == ⟨n,0⟩ do
        throw <| IO.userError s!"dot {m} {repr a} {t}"
      if m == 64 then IO.println t
      if (Quadratic.run i 1).isSome then throw <| IO.userError "fuel"
  let mut accepted := 0
  for s in [:240] do
    let rows := productRows 1 (-2) 5 ++ productRows 2 3 6 ++ parityRows 5 6 7 ++
      [[7,4],[-7,1,3]] ++ randomRows 4 (next s)
    let i := {make 7 rows s with proj := if s%3 == 0 then some [1,2,3,4] else none}
    let a := Quadratic.run i fuel
    if a.isSome then
      accepted := accepted+1
      check i a s!"weighted {s}"
  unless accepted > 160 do throw <| IO.userError s!"declines {accepted}"
  -- Observed products can have unequal fiber sizes. A projected
  -- tuple must be charged once regardless of extension count.
  let image := productRows 1 2 4 ++ productRows (-2) 3 5 ++ parityRows 4 5 6
  for s in [:16] do
    let i := {make 6 image s with proj := some [4,5,6]}
    check i (Quadratic.run i fuel) s!"nonuniform image {s}"
  let mut random := 0
  for s in [:500] do
    let i := make 7 (randomRows 7 (next s)) s
    let a := Quadratic.run i fuel
    if a.isSome then
      random := random+1
      check i a s!"random {s}"
  unless random > 20 do throw <| IO.userError s!"few random cases {random}"
  IO.println s!"quadratic all 2048 forms, {accepted}/240 weighted circuits, {random}/500 random"
