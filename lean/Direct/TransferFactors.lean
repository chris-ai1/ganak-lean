-- SPDX-License-Identifier: MIT
import Direct.TransferAxes

namespace Direct.Transfer
open Anchor

def transpose (g : Vec) : Vec := Id.run do
  let mut h := Array.replicate g.size 0
  for i in [:g.size] do
    for j in [:g.size] do
      if g[i]!.testBit j then h := h.modify j (· ||| 2^i)
  return h

/-- A 2-regular bipartite graph decomposes into alternating cycles.
Each cycle independently chooses which of its edges starts matching 1. -/
def cycles (g : Vec) : Nat := Id.run do
  let mut seen := Array.replicate g.size false
  let mut ways := 1
  for i in [:g.size] do
    if seen[i]! then continue
    ways := 2*ways
    let mut hit := g[i]!
    for _ in [:g.size] do
      let mut change := false
      for j in [:g.size] do
        if !seen[j]! && g[j]! &&& hit != 0 then
          hit := hit ||| g[j]!
          seen := seen.set! j true
          change := true
      if !change then break
  return ways

mutual
/-- Count ordered perfect matchings that cover g exactly. Cache under
arbitrary label permutations by sorting the transposed neighborhoods. -/
partial def plain (g : Vec) : M Nat := do
  let d := pop g[0]!
  guard (g.all fun v => pop v == d)
  if d ≤ 1 then return 1
  if d == 2 then return cycles g
  let key := (transpose g).qsort (· > ·)
  if let some z := (← get).factors.get? key then return z
  let z ← removeMatching g #[] (full g.size)
  guard ((← get).factors.size < 100000)
  modify fun s => {s with factors := s.factors.insert key z}
  return z

partial def removeMatching (g rest : Vec) (avail : Nat) : M Nat := do
  pay 1
  if avail == 0 then return ← plain rest
  let choices := g[rest.size]! &&& avail
  let mut z := 0
  for j in [:g.size] do
    if !choices.testBit j then continue
    let next := rest.push (g[rest.size]! ^^^ 2^j)
    z := z+(← removeMatching g next (avail ^^^ 2^j))
  return z
end

/-- Split the complement of the first factor into two regular factors.
used[k] contains the labels assigned to at least k+1 columns on the left.
A saturated label cannot be assigned again. Total degree forces equality
at every label when the last column has been placed. -/
partial def complete (b c : Group) (first left right used : Vec) : M Nat := do
  pay 1
  let i := left.size
  if i == first.size then return (← plain left)*(← plain right)
  let all := full first.size
  let avail := all ^^^ first[i]!
  let mut ban := if b.degree == 0 then all else used[b.degree-1]!
  let mut must := 0
  for j in [:i] do
    if b.conflict[i]!.testBit j then ban := ban ||| left[j]!
    if c.conflict[i]!.testBit j then must := must ||| right[j]!
  must := must &&& avail
  let pool := avail &&& (all ^^^ ban)
  let size := pop pool
  if must &&& ban != 0 || size < b.degree then return 0
  let mut z := 0
  let mut mask := pool
  for _ in [:if size == b.degree then 1 else full size] do
    if mask &&& must == must && pop mask == b.degree then
      let mut next := used
      for j in [:b.degree] do
        let hit := if j == 0 then mask else used[j-1]! &&& mask
        next := next.modify j (· ||| hit)
      z := z+(← complete b c first (left.push mask) (right.push (avail ^^^ mask)) next)
    mask := (mask-1) &&& pool
  return z

end Direct.Transfer
