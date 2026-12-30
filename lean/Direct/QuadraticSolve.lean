-- SPDX-License-Identifier: MIT
import Direct.QuadraticLift
import Direct.QuadraticRank

namespace Direct.Quadratic
open Lean Certify Search

def affineRow (p : Poly) : Nat :=
  p.foldl (fun row m => row ||| (if m == 0 then 1 else m <<< 1)) 0

def supportMask (p : Poly) : Nat := p.foldl (· ||| ·) 0

/-- Apply the solved affine equations from low to high pivots. A free
variable has one fresh coordinate. A pivot is a sum of earlier forms. -/
def coordinates (n : Nat) (basis : Affine.Basis) (fuel : Nat) : Option (Signals × Nat × Nat) := do
  let mut left := fuel
  let mut p : Signals := #[]
  let mut free := 0
  for v in [1:n+1] do
    if let some row := basis.pivots.get? v then
      let mut mask := (row ^^^ 2^v) >>> 1
      let mut a := if row.testBit 0 then [0] else []
      for _ in [:v] do
        if mask == 0 then break
        let j := mask.log2
        let cost := 1+a.length+p[j]!.length
        guard (cost ≤ left)
        left := left-cost
        a := plus a p[j]!
        mask := mask ^^^ 2^j
      p := p.push a
    else
      p := p.push [2^free]
      free := free+1
  return (p,free,left)

def substitute (forms : Signals) (p : Poly) (fuel : Nat) : Option (Poly × Nat) := do
  let mut h := {}
  let mut left := fuel
  for m in p do
    let a := if m == 0 then [0] else forms[m.log2]!
    let b := if linear m then [0] else forms[(m ^^^ 2^m.log2).log2]!
    let cost := 1+a.length*b.length
    guard (cost ≤ left)
    left := left-cost
    for x in a do
      for y in b do h := flip h (x ||| y)
  return (collect h,left)

structure Stats where
  left : Nat
  sums : Nat := 0
  systems : Nat := 0
  maxRank : Nat := 0
  indicators : Nat := 0

/-- Orthogonality of Boolean characters replaces a conjunction of m
equations by the average Walsh sum of their 2^m linear combinations.
Each character evaluation is polynomial in the number of roots. -/
def average (n : Nat) (eqs : Array Poly) (st : Stats) : Option (Nat × Stats) := do
  if eqs.isEmpty then return (2^n,st)
  let branches := 2^(min 18 eqs.size)
  let cost := branches*(n*n+1+eqs.foldl (fun z p => z+p.length) 0)
  if eqs.size > 18 || cost > st.left then
    let (a,left,peak) ← Rank.count n eqs st.left
    return (a,{st with left, indicators := max st.indicators peak, maxRank := max st.maxRank eqs.size})
  let forms := eqs.map (form n)
  let mut sum : Int := 2^n
  let mut current := Array.replicate (n+1) 0
  for k in [1:branches] do
    -- Successive Gray words differ at the least significant set bit of k.
    let j := (k ^^^ (k &&& (k-1))).log2
    let delta := forms[j]!
    for r in [:n+1] do current := current.modify r (· ^^^ delta[r]!)
    sum := sum + walsh current
  guard (sum ≥ 0 && sum.toNat % branches == 0)
  let updated := {st with left := st.left-cost, sums := st.sums+branches, maxRank := max st.maxRank eqs.size}
  return (sum.toNat/branches,updated)

/-- Eliminate affine side equations, then remove dependent polynomial
equations by Gaussian elimination on the monomial coefficient vectors. -/
def intersection (n : Nat) (eqs : List Poly) (st : Stats) : Option (Nat × Stats) := do
  let mut base : Affine.Basis := {}
  let mut nonlinear := []
  let mut left := st.left
  for p in eqs do
    let cost := p.length+1+(base.pivots.size+1)*(n/64+1)
    guard (cost ≤ left)
    left := left-cost
    if p.all linear then
      base := Affine.insert base (affineRow p)
      if base.inconsistent then return (0,{st with left})
    else nonlinear := p :: nonlinear
  let stats := {st with left, systems := st.systems+1}
  if nonlinear.isEmpty then return (2^(n-base.pivots.size),stats)
  let (coords,free,remaining) ← coordinates n base left
  left := remaining
  let mut pivots : HashMap Nat Poly := {}
  for p in nonlinear do
    let (a,rest) ← substitute coords p left
    left := rest
    let mut row := a
    for _ in [:pivots.size+1] do
      let some m := row.getLast? | break
      if m == 0 then return (0,{stats with left})
      let some prev := pivots.get? m | do
        pivots := pivots.insert m row
        break
      let cost := row.length + prev.length
      guard (cost ≤ left)
      left := left-cost
      row := plus row prev
  average free (pivots.toList.map Prod.snd).toArray {stats with left}

/-- Two root assignments in a projected fiber must agree on every
affine observation and satisfy the same affine equations. Check that the
remaining constraints and observations are constant on these cosets.
Then all images have the same number of witnesses. -/
def uniformFiber (n : Nat) (s : System) (observe : Array Nat) : Option Nat := do
  let mut b : Affine.Basis := {}
  let mut required := 0
  for p in s.equations ++ s.disjunctions.flatten ++ observe.toList.map (fun v => s.signals[v]!) do
    if p.all linear then
      -- A disjunct alone is not an equality or an observation.
      continue
    required := required ||| supportMask p
  for p in s.equations ++ observe.toList.map (fun v => s.signals[v]!) do
    if p.all linear then b := Affine.insert b ((affineRow p >>> 1) <<< 1)
  for c in s.disjunctions do
    for p in c do
      if p.all linear then
        guard ((Affine.insert b ((affineRow p >>> 1) <<< 1)).pivots.size == b.pivots.size)
  for j in [:n] do
    if required.testBit j then
      guard ((Affine.insert b (2^(j+1))).pivots.size == b.pivots.size)
  return 2^(n-b.pivots.size)

end Direct.Quadratic
