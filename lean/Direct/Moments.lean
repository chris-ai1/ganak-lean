-- SPDX-License-Identifier: MIT
import Direct.SelectorLayout

/- Optional selector counting by grouped inclusion-exclusion.
For a set T of permitted bridges, a private assignment with d enabled
selectors on those bridges has 2^d legal selector extensions. Multiply
the block sums, then alternate over T. Exact equal incidence columns
form a class of labelled rows, with binomial multiplicity. -/
namespace Direct.Moments
open Lean Certify Search SelectorLayout Obligations

abbrev Column := List Nat

structure Matrix where
  columns : Array Column
  multiplicities : Array Nat := #[]
  ends : Array Nat := #[]
deriving Inhabited

/-- Each selector must be owned by one block for this factorization.
Several selectors of the same bridge may belong to the same block.
Repeated occurrences of their option ID are intentional. -/
def owners (p : Plan) : Option (Array (List Site)) := do
  let mut owner := Array.replicate p.num p.layers.size
  for j in [:p.layers.size] do
    for (tag,_) in p.layers[j]!.block.guards do
      let k := tag.log2
      if p.initial.testBit k then continue
      guard (owner[k]! == p.layers.size || owner[k]! == j)
      owner := owner.set! k j
  let mut grouped := Array.replicate p.layers.size []
  for layer in p.layers do
    for r in layer.finish do
      for s in r do
        if p.initial.testBit s.id then continue
        guard (owner[s.id]! < p.layers.size)
        grouped := grouped.modify owner[s.id]! (s :: ·)
  return grouped

def matrix (p : Plan) (sites : Array (List Site)) : M Matrix := do
  let mut columns := Array.replicate p.links []
  let mut mult := #[]
  let mut ends := #[]
  let mut length := 0
  for j in [:p.layers.size] do
    let h ← histogram ⟨none,none⟩ p.layers[j]!.block
    charge (h.size*(1+sites[j]!.length))
    for (f,w) in h.toList do
      let [(0,bad)] := f | failure
      let id := mult.size
      for s in sites[j]! do
        if !bad.testBit s.id then
          columns := columns.modify s.row (id :: ·)
          length := length+1
      mult := mult.push w.full
      guard (mult.size ≤ 250000 && length ≤ 2000000)
    ends := ends.push mult.size
  return ⟨columns,mult,ends⟩

def binomials (n : Nat) : Array Int := Id.run do
  let mut a := #[]
  let mut k := 1
  for j in [:n+1] do
    let x := Int.ofNat k
    a := a.push (if (n-j)%2 == 0 then x else -x)
    k := k*(n-j)/(j+1)
  return a

def subtotal (m : Matrix) (powers : Array Nat) : Nat := Id.run do
  let mut start := 0
  let mut prod := 1
  for stop in m.ends do
    let mut total := 0
    for k in [start:stop] do
      total := total+(m.multiplicities[k]! <<< powers[k]!)
    prod := prod*total
    if prod == 0 then break
    start := stop
  return prod

def moments (m : Matrix) : M (Nat × Nat × Nat) := do
  let mut map : HashMap Column Nat := {}
  let mut work := 1+m.ends.size+m.multiplicities.size
  for c in m.columns do
    if c.isEmpty then return (0,0,0)
    charge (1+c.length)
    map := map.insert c (map.getD c 0+1)
  let mut groups := #[]
  let mut states := 1
  for (c,n) in map.toList do
    states := states*(n+1)
    guard (states ≤ 2000000)
    work := work+1+c.length
    groups := groups.push (c,binomials n)
  charge (states*work)
  let mut answer : Int := 0
  for state in [:states] do
    let mut code := state
    let mut coeff : Int := 1
    let mut powers := Array.replicate m.multiplicities.size 0
    for (c,b) in groups do
      let k := code%b.size
      code := code/b.size
      coeff := coeff*b[k]!
      for id in c do powers := powers.modify id (·+k)
    answer := answer+coeff*Int.ofNat (subtotal m powers)
  guard (answer ≥ 0)
  return (answer.toNat,groups.size,states)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let base := inputWork i+i.vars+1
  guard (i.vars ≤ 200000 && base < fuel && i.weights.isNone && i.cnf.length ≤ 150000)
  let shown := i.shown
  for v in [1:i.vars+1] do guard (inProj shown v)
  let rows ← normalize i
  guard (!rows.any List.isEmpty && rows.all fun r => r.length ≤ 128)
  let freq := frequencies rows
  let mut left := fuel-base
  for (t,w) in [(2,2),(1,2),(2,3),(1,3)] do
    guard (8*base ≤ left)
    left := left-8*base
    let some sys := candidates rows freq t w | continue
    let some p := plan i.vars ⟨none,none⟩ sys | continue
    let some sites := owners p | continue
    let (m,s) ← (matrix p sites).run { left }
    let ((v,classes,states),s) ← (moments m).run s
    let z := v <<< p.free.length
    return (⟨z,z,⟨z,0⟩,1⟩,s!"rows {p.links} classes {classes} terms {states} options {m.multiplicities.size} used {fuel-s.left}")
  none

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Moments
