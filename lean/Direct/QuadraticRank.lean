-- SPDX-License-Identifier: MIT
import Direct.QuadraticForm

/- An alternative to the Walsh average when many equations each have
private coordinates X but share the same word Y. Each private coordinate
may occur several times in one equation, never in two equations. -/
namespace Direct.Quadratic.Rank
open Lean

def ends (m : Nat) : Nat × Nat :=
  let v := m.log2
  (v,(m ^^^ 2^v).log2)

/-- Color the graph of products. Every variable appearing in multiple
equations must be on the shared side. Remaining components may be flipped. -/
def privateSide (n : Nat) (eqs : Array Poly) : Option (Array Bool) := do
  let mut adj : Array (List Nat) := Array.replicate n []
  let mut seen := 0
  let mut common := 0
  for p in eqs do
    let mut support := 0
    for m in p do
      support := support ||| m
      if linear m then continue
      let (x,y) := ends m
      adj := (adj.modify x (y :: ·)).modify y (x :: ·)
    common := common ||| (support &&& seen)
    seen := seen ||| support
  let mut marked := Array.replicate n false
  let mut xs := Array.replicate n false
  let mut queue := #[]
  for j in [:n] do
    if common.testBit j then
      queue := queue.push j
      marked := marked.set! j true
  let mut next := 0
  for j in [:n] do
    if j == queue.size then
      for _ in [:n] do
        if next == n || !marked[next]! then break
        next := next+1
      guard (next < n)
      marked := marked.set! next true
      xs := xs.set! next true
      queue := queue.push next
    let v := queue[j]!
    for w in adj[v]! do
      if marked[w]! then guard (xs[v]! != xs[w]!)
      else
        marked := marked.set! w true
        xs := xs.set! w (!xs[v]!)
        queue := queue.push w
  return xs

structure Equation where
  coefficients : List Nat
  rhs : Nat

/-- Decompose into a(Y)·X = b(Y), storing each affine function with its
constant in bit zero. The coloring guarantees that b contains no products. -/
def decompose (xs : Array Bool) (p : Poly) : Equation := Id.run do
  let mut coeff : HashMap Nat Nat := {}
  let mut rhs := 0
  for m in p do
    if m == 0 then rhs := rhs ^^^ 1
    else if linear m then
      let v := m.log2
      if xs[v]! then coeff := coeff.insert v (coeff.getD v 0 ^^^ 1)
      else rhs := rhs ^^^ (m <<< 1)
    else
      let (v,w) := ends m
      let (x,y) := if xs[v]! then (v,w) else (w,v)
      coeff := coeff.insert x (coeff.getD x 0 ^^^ 2^(y+1))
  return ⟨coeff.toList.map Prod.snd,rhs⟩

abbrev Space := List Nat
abbrev Sum := HashMap Space Int

/-- Reduced row echelon form is a canonical key for the intersection.
Inconsistent factors disappear. Identical factors add their signed
coefficients rather than collapsing to one Boolean indicator. -/
def impose (space : Space) (equations : List Nat) (fuel : Nat) :
    Option (Option Space × Nat) := do
  let mut left := fuel
  let mut rows := space
  for e in equations do
    let cost := 1+2*rows.length
    guard (cost ≤ left)
    left := left-cost
    let mut x := e
    for r in rows do
      if x.testBit r.log2 then x := x ^^^ r
    if x == 1 then return (none,left)
    if x == 0 then continue
    let pivot := x.log2
    let reduced := rows.map fun r => if r.testBit pivot then r ^^^ x else r
    rows := ((x :: reduced).toArray.qsort (· < ·)).toList
  return (some rows,left)

def add (s : Sum) (key : Space) (w : Int) : Sum :=
  let z := s.getD key 0 + w
  if z == 0 then s.erase key else s.insert key z

/-- With Y fixed, a single private row accepts the fraction
(1 - [a=0] + 2[a=0,b=0])/2 of all private words. Multiplication is
valid because the private words are disjoint. Rather than enumerate Y,
intersect the affine events and sum their exact cardinalities. -/
def count (n : Nat) (eqs : Array Poly) (fuel : Nat) : Option (Nat × Nat × Nat) := do
  let setup := n+1+eqs.foldl (fun c p => c+p.length+1) 0
  guard (setup ≤ fuel)
  let xs ← privateSide n eqs
  let cap := min 1500000 (fuel-setup)
  let mut left := cap
  let mut terms : Sum := ({} : Sum).insert [] 1
  let mut peak := 1
  for p in eqs do
    let e := decompose xs p
    let mut next := terms
    for (space,w) in terms.toList do
      let (z,balance) ← impose space e.coefficients left
      left := balance
      let some zeroCoeffs := z | continue
      next := add next zeroCoeffs (-w)
      let (a,balance) ← impose zeroCoeffs [e.rhs] left
      left := balance
      if let some ok := a then next := add next ok (2*w)
      guard (next.size ≤ 8192)
    terms := next
    peak := max peak terms.size
    if terms.isEmpty then break
  let mut sum : Int := 0
  for (space,w) in terms.toList do
    sum := sum + w * 2^(n-space.length)
  let den := 2^eqs.size
  guard (sum ≥ 0 && sum.toNat % den == 0)
  return (sum.toNat/den,fuel-setup-(cap-left),peak)

end Direct.Quadratic.Rank
