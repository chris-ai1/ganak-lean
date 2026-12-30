-- SPDX-License-Identifier: MIT
import Direct.DistanceNetwork

namespace Direct.Distance
open Lean Certify Search

/-- Each profile marks exactly the hidden clauses still required after
evaluating the shown bits. Keep the count of distinct prefixes alongside
their signed mass, including profiles of total mass zero. -/
abbrev Profiles := HashMap Nat Counts

def finish (net : Network) (profiles : Profiles) (fuel : Nat) : Option (Counts × Nat) := do
  let mut total := zero
  let mut state : Engine := {fuel}
  for (profile,z) in profiles.toList do
    let mut rs := net.base
    for j in [:net.obligations.size] do
      if profile.testBit j then rs := net.obligations[j]!.2 :: rs
    let cost := net.hidden.length + net.obligations.size + 1
    guard (cost ≤ state.fuel)
    state := {state with fuel := state.fuel-cost}
    let (a,t) ← visit ⟨none,none⟩ (min 1024 (2*net.hidden.length+2)) rs net.hidden state
    state := t
    if a.full > 0 then
      total := branches true total ⟨z.full*a.full,z.visible,z.mass⟩
  return (total,state.fuel)

/-- Saturated state stores only the number of unfulfilled hits.
257 denotes an unattainable threshold, even if it is later hit. -/
def thresholdProfiles (cfg : Config) (net : Network) : M (Profiles × Nat) := do
  guard (!net.obligations.isEmpty && net.obligations.size ≤ 24 && net.outputs ≤ 10)
  let mut tests := #[]
  let mut need := #[]
  let mut remaining := #[]
  for (root,c) in net.obligations do
    let t ← threshold root c
    tests := tests.push t
    need := need.push t.required
    let mut n := 0
    for j in [:net.visible.size] do
      if t.support.testBit j then n := n+1
    remaining := remaining.push n
  let mut states : HashMap (List Nat) Counts := {}
  states := states.insert need.toList one
  let mut peak := 1
  for i in [:net.visible.size] do
    charge (states.size*(50+4*tests.size))
    for j in [:tests.size] do
      if tests[j]!.support.testBit i then remaining := remaining.modify j (·-1)
    let mut next : HashMap (List Nat) Counts := {}
    for (state,z) in states.toList do
      let digits := state.toArray
      for bit in [false,true] do
        let mut rejected := false
        let mut key := #[]
        for j in [:tests.size] do
          let t := tests[j]!
          let hit := t.support.testBit i && t.center.testBit i != bit
          let missing := digits[j]! - if hit then 1 else 0
          if missing > remaining[j]! && t.residual.isEmpty then
            rejected := true
            break
          key := key.push (if missing > remaining[j]! then 257 else missing)
        if rejected then continue
        let a := product z (literal cfg net.visible[i]! bit)
        let k := key.toList
        next := next.insert k (branches true (next.findD k zero) a)
        guard (next.size ≤ 150000)
    states := next
    peak := max peak states.size
  let mut result : Profiles := {}
  for (state,z) in states.toList do
    let digits := state.toArray
    let mut mask := 0
    for j in [:tests.size] do
      if digits[j]! != 0 then mask := mask + 2^j
    result := result.insert mask (branches true (result.findD mask zero) z)
  return (result,peak)

/-- Return exact binomial volumes before starting the packed sweeps. -/
def ways (n r : Nat) : Nat := Id.run do
  let mut k := 1
  for j in [:min r (n-r)] do k := k*(n-j)/(j+1)
  return k

def advance (word : Nat) : Nat :=
  let step := word ^^^ (word &&& (word-1))
  let next := word+step
  next ||| (((next ^^^ word) >>> 2)/step)

/-- Bit-sliced population count. Each plane is a mask of the lanes whose
sum has that bit set. Comparing from the low bit up keeps one carry mask
for the test sum ≥ required, even for the final partial batch. -/
def packedHits (columns : Array Nat) (mask : Nat) (t : Test) : Nat := Id.run do
  let mut planes := #[]
  for j in [1:columns.size] do
    if !t.support.testBit (j-1) then continue
    let mut carry := if t.center.testBit (j-1) then mask ^^^ columns[j]! else columns[j]!
    for k in [:planes.size] do
      if carry == 0 then break
      let old := planes[k]!
      planes := planes.set! k (old ^^^ carry)
      carry := old &&& carry
    if carry != 0 then planes := planes.push carry
  if t.required >>> planes.size != 0 then return 0
  let mut pass := mask
  for k in [:planes.size] do
    pass := if t.required.testBit k then pass &&& planes[k]! else pass ||| planes[k]!
  return pass

def packedTests (net : Network) : M (Option (Array Test)) := do
  let mut out := #[]
  for (root,c) in net.obligations do
    if (3*root+3) > (← get).left/2 then return none
    let some test ← candidate root c | return none
    out := out.push test
  return some out

/-- Evaluate up to 64 actual visible points in parallel. A sufficient
conflict may reject a lane, but all surviving lanes retain every
unresolved hidden clause for exact counting in finish. -/
def batch (cfg : Config) (net : Network) (ball : Ball) (words : Array Nat)
    (profiles : Profiles) (packed : Option (Array Test)) : M Profiles := do
  let nodes := (← get).nodes
  let n := words.size
  charge (n*(net.visible.size+net.obligations.size+1))
  let mask := 2^n-1
  let mut columns := #[0]
  for j in [:net.visible.size] do
    let mut bits := 0
    for k in [:n] do
      if words[k]!.testBit j then bits := bits+2^k
    columns := columns.push bits
  let mut hits := #[]
  let mut conflict := 0
  if let some tests := packed then
    charge (tests.size*net.visible.size*10)
    hits := tests.map (packedHits columns mask)
    -- The conflict diagram was needed to bound the radii only. The
    -- exact profile check below already includes every obligation.
  else
    charge nodes.size
    let mut values := #[0,mask]
    for j in [2:nodes.size] do
      let t := nodes[j]!
      let select := columns[t.level]!
      values := values.push ((values[t.high]! &&& select) ||| (values[t.low]! &&& (mask ^^^ select)))
    conflict := values[ball.conflict]!
    hits := net.obligations.map (fun x => values[x.1]!)
  let mut result := profiles
  for k in [:n] do
    if conflict.testBit k then continue
    let mut profile := 0
    let mut rejected := false
    for j in [:net.obligations.size] do
      let (_,c) := net.obligations[j]!
      if hits[j]!.testBit k then continue
      if c.isEmpty then
        rejected := true
        break
      profile := profile+2^j
    if rejected then continue
    let mut price := Gauss.one
    if let some w := cfg.weights then
      for j in [:net.visible.size] do
        price := price*w.weights net.visible[j]! (words[k]!.testBit j)
    result := result.insert profile (branches true (result.findD profile zero) ⟨1,1,price⟩)
    guard (result.size ≤ 65536)
  return result

def ballProfiles (cfg : Config) (net : Network) (b : Ball) : M (Profiles × Nat × Nat) := do
  guard (net.obligations.size ≤ 4096)
  let mut candidates := 0
  for r in [b.lo:b.hi+1] do
    candidates := candidates + ways net.visible.size r
    guard (candidates ≤ 10000000)
  let packed ← packedTests net
  let mut out : Profiles := {}
  let mut words := #[]
  for r in [b.lo:b.hi+1] do
    let mut delta := 2^r-1
    for _ in [:ways net.visible.size r] do
      words := words.push (b.center ^^^ delta)
      if words.size == 64 then
        out ← batch cfg net b words out packed
        words := #[]
      if delta != 0 then delta := advance delta
  if !words.isEmpty then out ← batch cfg net b words out packed
  return (out,candidates,(packed.getD #[]).size)

end Direct.Distance
