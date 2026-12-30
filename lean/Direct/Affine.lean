-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Affine
open Lean Certify Search

/-- Each clause excludes a single tuple on its support. A complete
half-cube of distinct forbidden tuples of one parity encodes one XOR.
Bit zero is reserved for the right hand side of a linear equation. -/
structure Family where
  members : HashMap Nat Unit := {}
  rows : Rows := []

def extract (rs : Rows) : Array Nat × Rows := Id.run do
  let mut groups : HashMap (Nat × Bool) Family := {}
  let mut other := []
  for c in rs do
    if c.isEmpty || c.length > 16 then
      other := c :: other
      continue
    let mut support := 0
    let mut signs := 0
    let mut odd := false
    for x in c do
      let bit := 2 ^ x.natAbs
      support := support + bit
      if x < 0 then
        signs := signs + bit
        odd := !odd
    let key := (support,odd)
    let g := groups.findD key {}
    if !g.members.contains signs then
      groups := groups.insert key ⟨g.members.insert signs (),c :: g.rows⟩
  let mut eqs := #[]
  for ((mask,odd),g) in groups.toList do
    if g.members.size == 2 ^ ((g.rows.headD []).length-1) then
      eqs := eqs.push (mask + if odd then 0 else 1)
    else
      for c in g.rows do other := c :: other
  return (eqs,other)

structure Basis where
  pivots : HashMap Nat Nat := {}
  inconsistent : Bool := false

def insert (b : Basis) (row : Nat) : Basis := Id.run do
  let mut x := row
  for _ in [:b.pivots.size+1] do
    if x < 2 then return { b with inconsistent := b.inconsistent || x == 1 }
    let v := x.log2
    let some r := b.pivots.find? v | return { b with pivots := b.pivots.insert v x }
    x := x ^^^ r
  return b

/-- Count a linear system with a small residual CNF by inclusion-exclusion.
Every projected tuple has an equally large fiber for the XOR system,
and residual clauses must be constant across that fiber. -/
def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.weights.isNone && i.vars ≤ 8192 && i.vars+1 < fuel)
  let rs ← normalize i
  guard (volume rs * (1+i.vars/64) < fuel)
  let (eqs,other) := extract rs
  guard (!eqs.isEmpty && other.length ≤ 12)
  let shown := i.shown
  guard (other.all fun c => c.all fun x => inProj shown x.natAbs)
  let size := 2 ^ other.length
  let work := (eqs.size*2 + size*volume other)*(i.vars+1)*(i.vars/64+1)
  guard (work + volume rs * (1+i.vars/64) ≤ fuel)
  let mut hidden := 0
  let mut countHidden := 0
  for v in [1:i.vars+1] do
    if !inProj shown v then
      hidden := hidden + 2^v
      countHidden := countHidden+1
  let base := eqs.foldl insert {}
  if base.inconsistent then return ⟨0,0,.zero,1⟩
  let restricted := eqs.foldl (fun b x => insert b (x &&& hidden)) {}
  let mut sum : Int := 0
  for mask in [:size] do
    let mut b := base
    let mut bits := mask
    let mut odd := false
    for c in other do
      if bits%2 == 1 then
        odd := !odd
        for x in c do
          b := insert b (2^x.natAbs + if x < 0 then 1 else 0)
          if b.inconsistent then break
      bits := bits/2
      if b.inconsistent || bits == 0 then break
    if !b.inconsistent then
      let z : Int := 2^(i.vars-b.pivots.size)
      sum := if odd then sum-z else sum+z
  let fiber := 2^(countHidden-restricted.pivots.size)
  guard (sum ≥ 0 && sum.toNat % fiber == 0)
  let projected := sum.toNat / fiber
  return ⟨sum.toNat,projected,⟨projected,0⟩,1⟩
end Direct.Affine
