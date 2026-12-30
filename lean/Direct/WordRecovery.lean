-- SPDX-License-Identifier: MIT
import Direct.WordWiring

/- Recovery of folded final comparisons and high label bits. Every
inferred literal must be a consequence of the original control or data
clauses before the ordinary decoder sees the expanded representation. -/
namespace Direct.Words
open Lean Search

/-- Identify a repeated target among the short unary comparisons. The
candidate rank bits must also occur in guarded pair comparisons. -/
def candidates (n : Nat) (rows : CNF) : Option (IDs × Array Bool) := do
  let (gs,rs) ← switches n rows (indexRows n rows)
  let idx := indexRows n rs
  let mut hits := Array.replicate (n+1) 0
  let mut bits := Array.replicate (n+1) false
  for g in gs do
    if g.base.length == 2 then
      for z in g.tails do
        if let some l := parity rs idx[z.natAbs]! z.natAbs then
          hits := hits.modify l.a (·+1)
          hits := hits.modify l.b (·+1)
    else
      for z in g.base do
        let ids := idx[z.natAbs]!.filter (fun j => rs[j]!.length == 3)
        if let some l := parity rs ids z.natAbs then
          bits := (bits.set! l.a true).set! l.b true
  let target := (List.range (n+1)).filter fun v => hits[v]! ≥ 3 && !bits[v]!
  guard (target.length ≥ 2 && target.length ≤ 192)
  return (target,bits)

/-- Replace base ∨ literal by a private OR indicator and guarded bit
tests only when literal itself forces all target bits by propagation.
The original requirement is among the new tests. -/
def restore (n : Nat) (rows : CNF) (fuel : Nat) : Option (Cut × Nat) := do
  let (target,bits) ← candidates n rows
  for j in [:rows.size] do
    let row := rows[j]!
    if row.length != 3 then continue
    let base := row.filter (fun x => bits[x.natAbs]!)
    if base.length != 2 then continue
    let some lit := row.find? (fun x => target.contains x.natAbs) | continue
    let (result,s) ← propagate ([lit] :: rows.toList) (List.range n) {fuel}
    let some (_,fixed) := result | none
    let t : Int := n+1
    let mut expanded := rows.set! j (-t :: base)
    for x in base do expanded := expanded.push [-x,t]
    for v in target do
      let value ← fixed.get? v
      expanded := expanded.push [signed v (!value),t]
    return (← separate (n+1) expanded,s.fuel)
  none

/-- A high bit may occur exclusively in domain exclusions. A unique
proposal extends the label, and all its points are checked as usual. -/
def highBits (n : Nat) (c : Cut) : Cut := Id.run do
  let idx := indexRows n c.control
  let mut known := Array.replicate (n+1) false
  for group in c.bits do
    for v in group do known := known.set! v true
  for g in c.switches do known := known.set! g.id true
  let mut bits := c.bits
  for i in [:bits.size] do
    let group := bits[i]!
    if group.length ≥ 5 then continue
    let mut extras := []
    for j in idx[group.headD 0]! do
      let scope := c.control[j]!.map Int.natAbs
      if scope.length != group.length+1 || !group.all (scope.contains ·) then continue
      if let some v := scope.find? (fun x => !known[x]!) then
        if !extras.contains v then extras := v :: extras
    if let [v] := extras then
      bits := bits.set! i (v :: group)
      known := known.set! v true
  return { c with bits }

/-- A partial OR may leave an auxiliary undetermined on a single point
of a driver. Pin it only if the opposite polarity forbids every code of
some other label. This includes rank one for a driver with an operand. -/
def forcedAux (n : Nat) (c : Cut) (fuel : Nat) : Option (Cut × Nat) := do
  let idx := indexRows n c.control
  let mut mark := Array.replicate (n+1) false
  for xs in c.bits do
    for x in xs do mark := mark.set! x true
  for g in c.switches do mark := mark.set! g.id true
  let mut rs := c.control
  let mut left := fuel
  for v in [1:n+1] do
    if mark[v]! || idx[v]!.length < 3 || idx[v]!.length > 5 then continue
    let ids := idx[v]!
    if !ids.all (fun j => c.control[j]!.length == 2) then continue
    let some lit := c.control[ids.headD 0]!.find? (fun x => x.natAbs == v) | continue
    if !ids.all (fun j => c.control[j]!.contains lit) then continue
    let forced := ids.map fun j => (c.control[j]!.erase lit).headD 0
    let some group := c.bits.toList.find? (fun xs => forced.all fun x => xs.contains x.natAbs) | continue
    for ys in c.bits do
      if ys == group then continue
      let cost := volume c.control.toList + 2^ys.length*(idx[ys.headD 0]!.length+1)*16
      guard (left ≥ cost)
      left := left-cost
      let constraints := (idx[ys.headD 0]!).map fun j => c.control[j]!
      let mut covered := true
      for p in [:2^ys.length] do
        let assignment := forced ++ (ys.zipIdx.map fun (x,k) => signed x (!p.testBit k))
        if !constraints.any (fun row => row.all fun x => assignment.contains (-x)) then
          covered := false
          break
      if covered then
        rs := rs.push [lit]
        break
  return ({ c with control := rs },left)
end Direct.Words

namespace Direct.Words
/-- The extra guard, when needed, is fresh and uniquely determined. -/
def decode (n : Nat) (rows : CNF) (fuel : Nat) : Option (Nat × Cut × Nat) := do
  if let some c := separate n rows then return (n,c,fuel)
  guard (n < 60000)
  let (c,b) ← restore n rows fuel
  let (cut,left) ← forcedAux (n+1) (highBits (n+1) c) b
  return (n+1,cut,left)
end Direct.Words
