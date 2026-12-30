-- SPDX-License-Identifier: MIT
import Direct.Precheck
import Direct.Finite
open Direct Certify Precheck

def coloring (n k : Nat) (edge : Nat → Nat → Bool) : Search.Rows := Id.run do
  let mut cs := #[]
  let cell := fun v j => (Int.ofNat (v*k+j+1))
  for v in [:n] do
    cs := cs.push ((List.range k).map (cell v))
    for j in [:k] do
      for l in [:j] do cs := cs.push [-cell v j,-cell v l]
      for u in [:v] do
        if edge u v then cs := cs.push [-cell v j,-cell u j]
  return cs.toList

def problem (n : Nat) (rs : Search.Rows) : Input :=
  { make n rs 0 with weights := none, proj := none }

def exact (i : Input) (expected : Nat) : IO Unit := do
  let some a := Direct.Finite.run i budget | throw <| IO.userError "declined"
  unless same a ⟨expected,expected,⟨expected,0⟩,1⟩ do
    throw <| IO.userError s!"got {repr a} expected {expected}"

def main (args : List String) : IO Unit := do
  let count := arg args 0 500
  for s in [:count] do
    let n := 1+s%9
    let i := problem n (randomRows n s)
    check i (Direct.Finite.run i budget) s!"random {s}"
  for s in [:32] do
    let cs := coloring 3 3 (fun u v => s.testBit (u+v-1))
    let fixed := if s.testBit 3 then [[-3]] else []
    let wide := if s.testBit 4 then [[1,-5,9]] else []
    let signed := (fixed ++ wide ++ cs).map fun c => c.map fun x =>
      if (next (x.natAbs+s)).testBit 18 then -x else x
    let i := problem 10 signed
    check i (Direct.Finite.run i budget) s!"color {s}"
  for rs in ([[],[[]],[[1],[-1]],[[1,1,-2],[2,-2]],[[1,2,3,4],[-1,-2,-3,-4]]] : List Search.Rows) do
    let i := problem 4 rs
    check i (Direct.Finite.run i budget) "directed"
  for r in [2,3,4] do
    let rows := (coloring r 3 (fun _ _ => true)).filter fun c =>
      match c with
      | [a,b] => (a.natAbs-1)/3 != (b.natAbs-1)/3
      | _ => true
    for rs in [rows,rows.drop 1,rows ++ rows.take 1] do
      let i := problem (3*r) rs
      check i (Direct.Finite.run i budget) s!"pigeonhole {r}"
  exact (problem 120 (coloring 40 3 (fun u v => u+1 == v))) (3*2^39)
  exact (problem 100 (coloring 10 10 (fun _ _ => true))) 3628800
  exact (problem 110 (coloring 11 10 (fun _ _ => true))) 0
  exact (problem 512 [[1]]) (2^511)
  let i := problem 6 (coloring 2 3 (fun _ _ => true))
  for t in [0,1,6,40,120] do
    if let some a := Direct.Finite.run i t then
      unless same a (oracle i) do throw <| IO.userError "partial result"
  unless (Direct.Finite.run { i with proj := some [1] } budget).isNone &&
         (Direct.Finite.run (make 3 [[1]] 1) budget).isNone do
    throw <| IO.userError "unsupported mode"
  IO.println s!"Finite passed {count} random formulas, 32 signed colorings and directed cases"
