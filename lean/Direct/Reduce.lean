-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Reduce
open Lean Certify Search

def key (a b : Int) : Int × Int := if a < b then (a,b) else (b,a)

def deduplicate (rows : Rows) : Rows := Id.run do
  let mut seen : HashMap (List Int) Unit := {}
  let mut out := #[]
  for r in rows do
    let k := (r.foldl Array.push #[]).qsort (· < ·) |>.toList
    if seen.contains k then continue
    seen := seen.insert k ()
    out := out.push r
  return out.toList

def code (x : Int) : Nat := 2*x.natAbs + (decide (x<0)).toNat

def decode (n : Nat) : Int :=
  if n%2 == 0 then Int.ofNat (n/2) else -(Int.ofNat (n/2))

/-- Initial units, binary failed pairs, and linear incidence propagation.
The XOR of remaining literal codes gives the last unassigned literal
without rescanning wide rows. Input rows have already been normalized. -/
def closure (rows : Rows) (fuel : Nat) :
    Option (Option (Rows × Search.Trail) × Nat) := do
  let cost := 7*volume rows
  guard (cost ≤ fuel)
  let mut left := fuel-cost
  let mut todo : Array Int := #[]
  let mut seen : HashMap (Int × Int) Unit := {}
  let mut occ : HashMap Int (List Nat) := {}
  let mut sizes := #[]
  let mut masks := #[]
  for c in rows do
    let j := sizes.size
    let mut mask := 0
    match c with
    | [] => return (none,left)
    | [a] => todo := todo.push a
    | [a,b] =>
      if seen.contains (key a (-b)) then todo := todo.push a
      if seen.contains (key (-a) b) then todo := todo.push b
      seen := seen.insert (key a b) ()
    | _ => pure ()
    for x in c do
      mask := mask ^^^ code x
      occ := occ.insert x (j :: occ.getD x [])
    sizes := sizes.push c.length
    masks := masks.push mask
  let mut t : Search.Trail := {}
  let mut sat := Array.replicate sizes.size false
  for k in [:3*volume rows] do
    if k == todo.size then break
    let x := todo[k]!
    let sign := decide (x>0)
    if let some prev := t.get? x.natAbs then
      if prev != sign then return (none,left)
      continue
    t := t.insert x.natAbs sign
    let yes := occ.getD x []
    let no := occ.getD (-x) []
    let price := 1+yes.length+no.length
    guard (price ≤ left)
    left := left-price
    for j in yes do sat := sat.set! j true
    for j in no do
      if sat[j]! then continue
      let n := sizes[j]!-1
      if n == 0 then return (none,left)
      let mask := masks[j]! ^^^ code (-x)
      sizes := sizes.set! j n
      masks := masks.set! j mask
      if n == 1 then todo := todo.push (decode mask)
  if t.isEmpty then return (some (rows,t),left)
  let mut keep := #[]
  let mut j := 0
  for c in rows do
    if !sat[j]! then
      keep := keep.push (c.filter (fun x => !t.contains x.natAbs))
    j := j+1
  return (some (keep.toList,t),left)

end Direct.Reduce
