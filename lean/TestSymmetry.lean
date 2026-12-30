-- SPDX-License-Identifier: MIT
import Direct.Symmetry
import Direct.Precheck
open Certify Direct Direct.Precheck Direct.Search

def ordinary (n : Nat) (rs : Rows) : Input :=
  { make n rs 0 with proj := none, weights := none }

def paired (xs : List Int) : Rows := [xs,xs.map (-·)]

def grid (r c : Nat) : Rows := Id.run do
  let v := fun i j => Int.ofNat (1+i*c+j)
  let mut rs := []
  for i in [:r] do
    for j in [i+1:r] do
      for a in [:c] do
        for b in [a+1:c] do
          rs := paired [v i a,-v i b,-v j a,v j b] ++ rs
  return rs

def test (i : Input) : IO Symmetry.Trace := do
  let some (a,t) := Symmetry.runTrace i budget | throw <| IO.userError "unexpected decline"
  check i (some a) s!"{repr t}"
  unless t.used ≤ budget && t.signs+t.swaps > 0 do throw <| IO.userError "invalid trace"
  return t

def main (args : List String) : IO Unit := do
  let rs := paired [1,-2,3,-4]
  for rows in [rs, rs ++ rs.reverse ++ [[1,-1],[1,1,-2,3,-4]], rs ++ [[5],[-5]],
      rs ++ [[1,-2],[-1,2]]] do
    let _ ← test (ordinary 7 rows)
  let i := ordinary 4 rs
  for bad in [ordinary 4 (rs.drop 1), ordinary 4 (rs ++ [[1]]),
      ordinary 4 (rs ++ [[1,2,3]]), {i with proj := some [1,2,3]}, make 4 rs 1] do
    unless (Symmetry.run bad budget).isNone do throw <| IO.userError "invalid certificate"
  for (r,c) in [(2,3),(3,3),(3,4),(2,6)] do
    let p := ordinary (r*c) (grid r c)
    let t ← test p
    unless t.swaps ≥ 2 && t.signs > 0 do throw <| IO.userError "missing orbit reductions"
    IO.println s!"{r}x{c} {repr t}"
    for fuel in [0,50,500,5000,t.used/2,t.used-1,t.used] do
      if let some (a,tr) := Symmetry.runTrace p fuel then
        unless tr.used ≤ fuel do throw <| IO.userError "fuel overrun"
        check p (some a) s!"budget {fuel}"
  -- Check a wide, sparse input without enumerating its 124 free bits.
  let some wide := Symmetry.run (ordinary 128 rs) budget | throw <| IO.userError "wide decline"
  unless wide.models == 14*2^124 do throw <| IO.userError "free dimensions"
  -- Signed renamings, reordered rows, duplicated clauses and small
  -- symmetry-breaking side conditions retain the original CNF as oracle.
  for seed in [:16] do
    let rename := fun x : Int =>
      let y := Int.ofNat (1+(x.natAbs*5+seed)%9)
      if (x > 0) == (next seed).testBit x.natAbs then y else -y
    let rows := ((grid 3 3).map (fun c => (c.map rename).reverse)).reverse
    let _ ← test (ordinary 9 (rows ++ rows.take 3))
    for side in [[[1]], [[-2,3]], [[-1,4],[1,-4]]] do
      let p := ordinary 9 (side ++ rows)
      if let some a := Symmetry.run p budget then check p (some a) s!"restricted {seed}"
  let count := arg args 0 128
  let mut accepted := 0
  for seed in [:count] do
    let n := 4+seed%5
    let mut rows := paired ([1,2,3,4].map fun x : Int => if seed.testBit x.natAbs then x else -x)
    for c in randomRows n seed do
      if c.length == 4 then rows := paired c ++ rows
      else if c.length ≤ 2 && seed%2 == 0 then rows := c :: rows
    let p := ordinary n rows
    if let some a := Symmetry.run p budget then
      check p (some a) s!"random {seed}"
      accepted := accepted+1
  unless accepted > 0 do throw <| IO.userError "no random certificates"
  IO.println s!"Signed comparisons passed {accepted}/{count} random certificates"
