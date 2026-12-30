-- SPDX-License-Identifier: MIT
import Direct.Control

namespace Direct.Relations
open Lean Certify Search

/- A row chooses a nonempty subset of labels. Binary exclusions split
the cells into independent graphs (often one per label). Index a
vertex by its row. A graph may omit rows but must not repeat a row.
Equal graphs share their independent-set tables, retaining multiplicity. -/
abbrev Graph := Array Nat

def decode (rs : Rows) : Option (Nat × Nat × HashMap Graph Nat) := do
  let mut owner : HashMap Int Nat := {}
  let mut r := 0
  let mut edges := []
  for c in rs do
    if let [a,b] := c then
      edges := [a,b] :: edges
      continue
    guard (c.length ≥ 3 && r < 16)
    for x in c do
      guard (!owner.contains x && !owner.contains (-x))
      owner := owner.insert x r
    r := r+1
  guard (r > 0 && !edges.isEmpty)
  let mut graphs : HashMap Graph Nat := {}
  let inc := incidence edges
  for p in components ⟨none,none⟩ (edges.foldl Array.push #[]) inc do
    let mut g := Array.replicate r 0
    for v in p.vars do
      let some i := owner.get? v <|> owner.get? (-(v:Int)) | none
      guard (g[i]! == 0)
      g := g.set! i (2^i)
    for c in p.rows do
      let [a,b] := c | none
      let i ← owner.get? (-a)
      let j ← owner.get? (-b)
      g := g.modify i (· ||| 2^j)
      g := g.modify j (· ||| 2^i)
    graphs := graphs.insert g (1+graphs.getD g 0)
  for (x,i) in owner.toList do
    if inc.contains x.natAbs then continue
    let g := (Array.replicate r 0).set! i (2^i)
    graphs := graphs.insert g (1+graphs.getD g 0)
  return (r,owner.size,graphs)

/-- For each subset of enabled rows, count the independent sets
entirely contained in it by including or omitting its highest vertex. -/
def independent (g : Graph) : Array Nat := Id.run do
  let mut counts := #[1]
  for mask in [1:2^g.size] do
    let i := mask.log2
    let other := mask-2^i
    let remain := other ^^^ (other &&& g[i]!)
    counts := counts.push (counts[other]! + if g[i]! == 0 then 0 else counts[remain]!)
  return counts

def run (i : Input) (fuel : Nat) : Option Answer := do
  let cost := 20*(i.vars+1+inputWork i)
  guard (i.vars ≤ 32768 && i.weights.isNone && cost < fuel)
  let shown := i.shown
  guard ((List.range i.vars).all fun j => inProj shown (j+1))
  let (r,used,graphs) ← decode (← normalize i)
  let size := 2^r
  guard (size*(1+r+graphs.size*(used/64+8)) ≤ fuel-cost && size*(1+used/64) ≤ 4000000)
  let mut products := Array.replicate size 1
  for (g,k) in graphs.toList do
    let t := independent g
    for m in [:size] do products := products.modify m (· * t[m]!^k)
  -- Exclude the union of events "row j is empty".
  let mut total : Int := 0
  for m in [:size] do
    let mut neg := false
    for j in [:r] do
      if !m.testBit j then neg := !neg
    let z := Int.ofNat products[m]!
    total := total + if neg then -z else z
  guard (total ≥ 0)
  let n := total.toNat*2^(i.vars-used)
  return ⟨n,n,⟨n,0⟩,1⟩

/-- Complementary four-literal clauses are one not-all-equal
constraint. Encode disagreement with the first literal as an OR of
three affine comparisons. For a complement-closed formula the global
reflection gives a factor of two, even with unused coordinates. -/
def comparisons (i : Input) (fuel : Nat) : Option Answer := do
  let cost := 32*(inputWork i+i.vars+1)
  guard (i.weights.isNone && i.vars ≤ 4096 && cost < fuel)
  let shown := i.shown
  guard ((List.range i.vars).all fun j => inProj shown (j+1))
  let rs ← normalize i
  let mut known : HashMap (List Int) Unit := {}
  for c in rs do
    guard (c.length == 4 || c.length ≤ 2)
    let key := (c.foldl Array.push #[]).qsort (fun x y => x.natAbs < y.natAbs)
    known := known.insert key.toList ()
  let mut forms := []
  let mut symmetric := true
  let mut anchor := 0
  for (c,_) in known.toList do
    let paired := known.contains (c.map (-·))
    if !paired then symmetric := false
    if let [x,y,z,w] := c then
      guard paired
      if x < 0 then continue
      anchor := x.natAbs
      let cmp := fun a : Int => 2^x.natAbs + 2^a.natAbs + if a > 0 then 1 else 0
      forms := [cmp y,cmp z,cmp w] :: forms
    else forms := c.map Control.atom :: forms
  guard (anchor > 0)
  let b := if symmetric then Affine.insert {} (2^anchor) else {}
  let a ← Control.count i.vars b forms (fuel-cost)
  let z := if symmetric then 2*a else a
  return ⟨z,z,⟨z,0⟩,1⟩
end Direct.Relations
