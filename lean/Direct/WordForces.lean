-- SPDX-License-Identifier: MIT
import Direct.WordLayout
import Direct.WordDiagram

/- Pointwise propagation for an operator without a complete topological
table program. A literal may acquire different unit proofs on different
regions of the source space. Every region must end in a total model. -/
namespace Direct.Words.Forces
open Lean Diagram

def lit (mask : Nat) (x : Int) (v : Nat) : Diagram.M Nat := do
  if x ≥ 0 then return v
  if mask == 0 then return ← Diagram.combine 2 1 v
  return mask ^^^ v

def meet (mask a b : Nat) : Diagram.M Nat :=
  if mask == 0 then Diagram.combine 0 a b else pure (a &&& b)

def join (mask a b : Nat) : Diagram.M Nat :=
  if mask == 0 then Diagram.combine 1 a b else pure (a ||| b)

def forceRow (mask : Nat) (row : Row) (pos neg : Array Nat) :
    Diagram.M (Array Nat × Array Nat × Bool) := do
  let cost := (1+mask.log2/64)*(1+row.length*row.length)
  guard ((← get).left ≥ cost)
  modify fun s => {s with left := s.left-cost}
  let mut yes := pos
  let mut no := neg
  let mut change := false
  for x in row do
    let mut region := max mask 1
    for y in row do
      if x == y then continue
      region ← meet mask region (if y > 0 then no[y.natAbs]! else yes[y.natAbs]!)
      if region == 0 then break
    let v := x.natAbs
    let old := if x > 0 then yes[v]! else no[v]!
    let new ← join mask old region
    if old == new then continue
    change := true
    if x > 0 then yes := yes.set! v new else no := no.set! v new
    guard ((← meet mask yes[v]! no[v]!) == 0)
  return (yes,no,change)

def evaluate (mask : Nat) (known : Array Bool) (rows : CNF) (inputs : Array Row)
    (output : Row) (init : Array Nat) (args : List (List Nat)) : Diagram.M (List Nat) := do
  guard (args.length == inputs.size)
  let mut yes := Array.replicate init.size 0
  let mut no := yes
  for v in [:known.size] do
    if known[v]! then
      yes := yes.set! v init[v]!
      no := no.set! v (← lit mask (-1) init[v]!)
  for (port,word) in inputs.toList.zip args do
    guard (port.length == word.length)
    for (x,z) in port.zip word do
      let v := x.natAbs
      guard (yes[v]! == 0 && no[v]! == 0)
      yes := yes.set! v (← lit mask x z)
      no := no.set! v (← lit mask (-x) z)
  for _ in [:256] do
    let mut change := false
    for row in rows do
      let (a,b,changed) ← forceRow mask row yes no
      yes := a
      no := b
      change := change || changed
    if !change then break
  let full := max 1 mask
  for row in rows do
    let mut sat := 0
    for x in row do
      let v := x.natAbs
      guard ((← join mask yes[v]! no[v]!) == full)
      sat ← join mask sat (if x > 0 then yes[v]! else no[v]!)
    guard (sat == full)
  let mut out := #[]
  for x in output do
    let v := x.natAbs
    guard ((← join mask yes[v]! no[v]!) == full)
    out := out.push (if x > 0 then yes[v]! else no[v]!)
  return out.toList
end Direct.Words.Forces
