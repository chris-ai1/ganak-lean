-- SPDX-License-Identifier: MIT
import Direct.AnchorCore

namespace Direct.Anchor
open Lean

inductive Mode where
  | fixed  -- A chosen set must meet eligibility.
  | single -- Pick one eligible slot.
  | subset -- Pick any subset intersecting eligibility.
deriving Inhabited, BEq, Hashable, Repr, Ord

structure Rule where
  slots : Nat
  eligible : Nat
  mode : Mode
deriving Inhabited, BEq, Hashable, Repr, Ord

abbrev Rules := Array Rule

def Rule.mass (r : Rule) (hits : Nat) : Nat :=
  if hits == 0 then 0 else
  match r.mode with
  | .fixed => 1
  | .single => hits
  | .subset =>
    let d := pop r.slots
    2^d - 2^(d-hits)

def representatives (q k : Nat) (active : Rules) (last : Vec) : Vec := Id.run do
  let nr := active.size
  let mut classes : HashMap Nat Nat := {}
  let mut rep := #[]
  for j in [:q] do
    let mut key := 0
    for i in [:nr] do
      if last[i]! > k && active[i]!.slots.testBit j then key := key ||| 2^i
    let dst := classes.getD key j
    classes := classes.insert key dst
    rep := rep.push dst
  return rep

def advance (q k j : Nat) (active : Rules) (order last rep state : Vec) :
    Option (Vec × Nat) := do
  let nr := active.size
  let mut mult := state[nr+j]!
  let mut dst := state.set! (nr+j) (mult-1)
  for i in [:nr] do
    if last[i]! < k then continue
    let r := active[i]!
    if r.eligible.testBit order[k]! && r.slots.testBit j then dst := dst.modify i (·+1)
    if last[i]! == k then
      mult := mult*r.mass dst[i]!
      dst := dst.set! i 0
      if mult == 0 then break
  if mult == 0 then none
  for u in [:q] do
    if rep[u]! != u then
      let count := dst[nr+u]!
      dst := dst.modify (nr+rep[u]!) (·+count)
      dst := dst.set! (nr+u) 0
  return (dst,mult)

/-- A state records the number of eligible labels already assigned to
each outstanding rule, then the multiplicity of each unused slot class.
Classes may merge as soon as the last distinguishing rule is priced. -/
def permutations (q : Nat) (rules : Rules) : M Nat := do
  pay (1+rules.size*q)
  let mut factor := 1
  let mut active := #[]
  let mut uses := Array.replicate q 0
  for r in rules do
    if r.eligible == 0 || r.slots == 0 then return 0
    if r.eligible == full q || r.slots == full q then
      factor := factor*r.mass (pop (r.slots &&& r.eligible))
    else
      active := active.push r
      for j in [:q] do
        if r.eligible.testBit j then uses := uses.modify j (·+1)
  if active.isEmpty then return factor*fact q
  let order := (Array.range q).qsort fun a b =>
    uses[a]! > uses[b]! || (uses[a]! == uses[b]! && a < b)
  let nr := active.size
  let mut last := Array.replicate nr 0
  for i in [:nr] do
    for k in [:q] do
      if active[i]!.eligible.testBit order[k]! then last := last.set! i k
  let initial := Array.replicate nr 0 ++ Array.replicate q 1
  let mut states : HashMap Vec Nat := ({} : HashMap Vec Nat).insert initial 1
  for k in [:q] do
    pay ((nr+q)*q)
    let rep := representatives q k active last
    let mut next : HashMap Vec Nat := {}
    for (state,weight) in states.toList do
      pay q
      for j in [:q] do
        let count := state[nr+j]!
        if count == 0 then continue
        pay (nr+q)
        let some (dst,mult) := advance q k j active order last rep state | continue
        next := next.insert dst (next.getD dst 0 + weight*mult)
        guard (next.size ≤ 50000 && next.size*(nr+q) ≤ 4000000)
    if next.isEmpty then return 0
    modify fun w => {w with peakStates := max w.peakStates next.size}
    states := next
  let [(_,ways)] := states.toList | failure
  return factor*ways

end Direct.Anchor
