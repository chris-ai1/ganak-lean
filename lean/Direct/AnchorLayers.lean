-- SPDX-License-Identifier: MIT
import Direct.AnchorCore

namespace Direct.Anchor
open Lean Certify Search

-- Match cells missing from a positive scope. Degree and every known edge
-- or nonedge must agree. The names array uses n as the unassigned marker.
partial def align (g : Graph) (degree specified pattern unknown names : Vec)
    (k : Nat) : M (Option Vec) := do
  if k == unknown.size then return some names
  let v := unknown[k]!
  pay names.size
  for i in [:names.size] do
    if names[i]! != g.adj.size || degree[i]! != g.adj[v]!.size then continue
    pay names.size
    let mut valid := true
    for j in [:names.size] do
      if names[j]! != g.adj.size && specified[i]!.testBit j &&
          pattern[i]!.testBit j != g.edge v names[j]! then
        valid := false
        break
    if valid then
      if let some fit ← align g degree specified pattern unknown (names.set! i v) (k+1) then
        return some fit
  return none

structure Layers where
  degree : Vec
  known : Vec
  pattern : Vec
  copies : Matrix
  unknown : Matrix
  eligible : Vec
  best : Nat

def scanLayers (raw : Raw) (n m q : Nat) : Option Layers := do
  let mut owner := Array.replicate n m
  let mut degree := Array.replicate m 0
  for i in [:m] do
    let c := raw.covers[i]!
    degree := degree.set! i raw.adj[c[0]!]!.size
    for x in c do
      guard (owner[x]! == m && raw.adj[x]!.size == degree[i]!)
      owner := owner.set! x i
  let mut seen := Array.replicate n false
  let mut copies := #[]
  let mut unknown := #[]
  let mut best := 0
  let mut eligible := Array.replicate m 0
  let mut known := Array.replicate m 0
  let mut pattern := Array.replicate m 0
  for v in [:n] do
    if seen[v]! then continue
    let mut comp := #[v]
    seen := seen.set! v true
    for k in [:m] do
      guard (k < comp.size)
      for u in raw.adj[comp[k]!]! do
        if !seen[u]! then
          seen := seen.set! u true
          comp := comp.push u
    guard (comp.size == m)
    let mut names := Array.replicate m n
    let mut missing := #[]
    for x in comp do
      let i := owner[x]!
      if i == m then missing := missing.push x
      else
        guard (names[i]! == n)
        names := names.set! i x
        eligible := eligible.modify i (· ||| 2^copies.size)
    for i in [:m] do
      if names[i]! == n then continue
      for j in [:m] do
        if names[j]! == n then continue
        let e := raw.edge names[i]! names[j]!
        guard (!known[i]!.testBit j || e == pattern[i]!.testBit j)
        known := known.modify i (· ||| 2^j)
        if e then pattern := pattern.modify i (· ||| 2^j)
    copies := copies.push names
    unknown := unknown.push missing
    if missing.size < unknown[best]!.size then best := copies.size-1
  guard (copies.size == q)
  return ⟨degree,known,pattern,copies,unknown,eligible,best⟩

def layers (raw : Raw) : Trial Problem := do
  let n := raw.adj.size
  let m := raw.covers.size
  let q := n/m
  guard (m ≤ 256 && q ≥ 2 && q ≤ 64 && q*m == n)
  pay (q*m*m)
  let some ⟨degree,known,pattern,copies,unknown,eligible,best⟩ := scanLayers raw n m q | failure
  let ref ← OptionT.mk (align raw.toGraph degree known pattern unknown[best]! copies[best]! 0)
  let mut g := Graph.empty m
  for i in [:m] do
    for j in [:i] do
      if raw.edge ref[i]! ref[j]! then g := g.connect i j
  let mut p : Problem := ⟨g,q,eligible,#[],false,"layers"⟩
  let all := Array.replicate m (full m)
  for a in [:q] do
    let fit ← OptionT.mk (align raw.toGraph degree all g.edges unknown[a]! copies[a]! 0)
    for i in [:m] do p := pin raw p i a fit[i]!
  return p

end Direct.Anchor
