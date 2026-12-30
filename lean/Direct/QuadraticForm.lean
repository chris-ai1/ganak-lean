-- SPDX-License-Identifier: MIT
import Direct.Circuit

namespace Direct.Quadratic
open Lean Certify Search

/- A Boolean monomial is the bit set of its variables. Multiplication
uses OR because x² = x. A polynomial is a sorted list without repeats,
including monomial zero iff the constant coefficient is one. -/
abbrev Poly := List Nat

def flip (h : HashMap Nat Unit) (m : Nat) : HashMap Nat Unit :=
  if h.contains m then h.erase m else h.insert m ()

def collect (h : HashMap Nat Unit) : Poly :=
  ((h.toList.map Prod.fst).toArray.qsort (· < ·)).toList

def plus (a b : Poly) : Poly := collect (b.foldl flip (a.foldl flip {}))

def complement (a : Poly) : Poly :=
  match a with
  | 0 :: tail => tail
  | xs => 0 :: xs

def linear (m : Nat) : Bool := m &&& (m-1) == 0
def quadratic (m : Nat) : Bool := linear (m &&& (m-1))

def mul (a b : Poly) : Poly := Id.run do
  let mut h := {}
  for x in a do
    for y in b do h := flip h (x ||| y)
  return collect h

/-- Slot zero holds the affine part with its constant at bit zero.
Slot i>0 holds the neighbours j<i of variable i in the quadratic graph. -/
abbrev Form := Array Nat

def form (n : Nat) (p : Poly) : Form := Id.run do
  let mut rows := Array.replicate (n+1) 0
  for m in p do
    if m == 0 then rows := rows.modify 0 (· ^^^ 1)
    else if linear m then rows := rows.modify 0 (· ^^^ (m <<< 1))
    else
      let x := m.log2
      rows := rows.modify (x+1) (· ^^^ ((m ^^^ 2^x) <<< 1))
  return rows

/-- Add the product of two affine forms to a quadratic form. The
diagonal of the outer product contributes linear coefficients. -/
def addProduct (q : Form) (a b limit : Nat) : Form := Id.run do
  let mut rows := q
  let diagonal := (a &&& b) ^^^ (if a.testBit 0 then b else 0) ^^^ (if b.testBit 0 then a else 0)
  rows := rows.modify 0 (· ^^^ diagonal)
  let mut low := 0
  for j in [1:limit] do
    let mask := (if a.testBit j then b else 0) ^^^ (if b.testBit j then a else 0)
    rows := rows.modify j (· ^^^ (mask &&& low))
    low := low + 2^j
  return rows

/-- Exact Walsh sum of a quadratic Boolean function. Eliminate a pair
x,y with coefficient one on xy. Summing (-1)^(xy+xA+yB+C) over the
pair gives 2*(-1)^(AB+C). The erased row y later contributes this 2.
Isolated linear variables cancel; isolated unused variables double the
result. This works for non-bipartite graphs too. -/
def walsh (q : Form) : Int := Id.run do
  let mut rows := q
  let mut free := 0
  for j in [1:q.size] do
    let x := q.size-j
    let neighbours := rows[x]!
    let l := rows[0]!
    if neighbours == 0 then
      if l.testBit x then return 0
      free := free+1
      continue
    let y := neighbours.log2
    let a := (neighbours ^^^ 2^y) + if l.testBit x then 1 else 0
    let mut b := rows[y]! + if l.testBit y then 1 else 0
    rows := rows.set! y 0
    if l.testBit y then rows := rows.set! 0 (l ^^^ 2^y)
    for k in [y+1:x] do
      if rows[k]!.testBit y then
        b := b + 2^k
        rows := rows.modify k (· ^^^ 2^y)
    rows := addProduct rows a b x
  return if rows[0]!.testBit 0 then -(2^(free : Nat)) else 2^free

end Direct.Quadratic
