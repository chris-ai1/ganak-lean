-- SPDX-License-Identifier: MIT
import Direct.AnchorLayers

namespace Direct.Anchor
open Lean Certify Search

partial def findClique (g : Graph) (q : Nat) (chosen candidates : Vec) : M (Option Vec) := do
  if chosen.size == q then return some chosen
  pay (1+candidates.size)
  for j in [:candidates.size] do
    if chosen.size+candidates.size < q+j then break
    let x := candidates[j]!
    pay candidates.size
    let rest := (candidates.extract (j+1) candidates.size).filter (g.edge x)
    if let some fit ← findClique g q (chosen.push x) rest then return some fit
  return none

/-- A partition into exclusion cliques has capacity n/q. Uniform cover
incidence forces this bound to be met. For irregular incidence, require
each group of k covered cells to support k disjoint covers locally. -/
def tighten (raw : Raw) : M (Raw × Bool) := do
  let n := raw.adj.size
  let q := raw.covers[0]!.size
  guard (q ≥ 3 && q ≤ 64 && n%q == 0 && n/q ≤ 256)
  let mut mult := Array.replicate n 0
  let mut missing := false
  for c in raw.covers do
    guard (c.size == q)
    pay (q*q)
    for v in c do
      mult := mult.modify v (·+1)
      if c.any (fun u => u != v && !raw.edge u v) then missing := true
  if !missing then return (raw,false)
  guard (!mult.contains 0)
  let mut blocks := #[]
  let mut index := Array.replicate n n
  for v in [:n] do
    if index[v]! != n then continue
    let candidates := (raw.adj[v]!.filter (fun u => index[u]! == n)).qsort (· < ·)
    let some block ← findClique raw.toGraph q #[v] candidates | failure
    for u in block do index := index.set! u blocks.size
    blocks := blocks.push (block.qsort (· < ·))
  if mult.any (· != mult[0]!) then
    let mut groups : HashMap Nat (Nat × Nat) := {}
    for c in raw.covers do
      pay (q*q)
      let scope := c.foldl (fun s v => s ||| 2^index[v]!) 0
      let vars := c.foldl (fun s v => s ||| 2^v) 0
      let (seen,k) := groups.getD scope (0,0)
      guard (seen &&& vars == 0)
      groups := groups.insert scope (seen ||| vars,k+1)
    for (scope,_,k) in groups.toList do guard (pop scope == k)
  let mut g := raw.toGraph
  for c in raw.covers do
    for u in c do
      for v in c do
        if u < v then g := g.connect u v
  return (⟨g,raw.covers ++ blocks,raw.units⟩,true)

/-- Each chosen cell propagates a labeling to its neighbors via perfect
matchings. Validate every inter-cell edge in both directions. All original
covers are q-cliques, hence either a cell or one label over q adjacent cells. -/
def product (raw : Raw) (covers : HashMap Vec Unit) (seed : Vec) (tight : Bool) :
    Option Problem := do
  let n := raw.adj.size
  let q := seed.size
  let m := n/q
  let mut owner := Array.replicate n m
  let mut label := Array.replicate n 0
  let mut cells := #[seed]
  for j in [:q] do
    owner := owner.set! seed[j]! 0
    label := label.set! seed[j]! j
  for i in [:m] do
    guard (i < cells.size)
    let cell := cells[i]!
    guard (covers.contains (cell.qsort (· < ·)))
    for y in raw.adj[cell[0]!]! do
      if owner[y]! != m then continue
      guard (cells.size < m)
      let mut next := #[y]
      for j in [1:q] do
        for z in raw.adj[y]! do
          if owner[z]! != i && raw.edge cell[j]! z then next := next.push z
        guard (next.size == j+1)
      for j in [:q] do
        guard (owner[next[j]!]! == m)
        owner := owner.set! next[j]! cells.size
        label := label.set! next[j]! j
      cells := cells.push next
  let mut g := Graph.empty m
  for v in [:n] do
    for u in raw.adj[v]! do
      if owner[v]! != owner[u]! then
        guard (label[v]! == label[u]!)
        g := g.connect owner[v]! owner[u]!
  for i in [:m] do
    for j in g.adj[i]! do
      for k in [:q] do guard (raw.edge cells[i]![k]! cells[j]![k]!)
  let mut p : Problem := ⟨g,q,Array.replicate m (full q),#[],true,if tight then "compact" else "product"⟩
  for v in [:n] do p := pin raw p owner[v]! label[v]! v
  return p

/-- A valid product can have several label axes. The consumer may
reject one axis and continue with the remaining verified seeds without
resetting the decoding allowance. A successful none denotes inconsistent
units, while exhaustion and unsupported structures fail in M. -/
def decodeFor (i : Input) (accept : Problem → Bool) : M (Option Problem) := do
  guard (i.vars ≥ 1 && i.vars ≤ 4096 && i.cnf.length ≤ 100000 && i.weights.isNone)
  pay (i.vars*i.vars+8*(1+i.vars+inputWork i))
  let shown := i.shown
  guard ((Array.range i.vars).all fun j => inProj shown (j+1))
  let some rows := normalize i | failure
  let some raw ← incidence i.vars rows | return none
  if let some p ← (layers raw).run then
    if accept p then return some p
  let (tight,taken) ← tighten raw
  let mut known : HashMap Vec Unit := {}
  for c in tight.covers do known := known.insert c ()
  let q := tight.covers[0]!.size
  let m := i.vars/q
  -- A new neighboring cell is discovered at most once. Charge a full
  -- pass over its adjacency list for each of the q possible labels.
  let incidenceCost := tight.adj.foldl (fun cost ns => cost+1+ns.size) 0
  let seedCost := i.vars+m*m+(q+2)*incidenceCost
  for c in tight.covers do
    if c[0]! != 0 then continue
    pay seedCost
    if let some p := product tight known c taken then
      if accept p then return some p
  failure

def decode (i : Input) : M (Option Problem) := decodeFor i (fun _ => true)

def answer (z : Nat) : Answer := ⟨z,z,⟨z,0⟩,1⟩
end Direct.Anchor
