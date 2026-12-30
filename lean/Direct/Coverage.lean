-- SPDX-License-Identifier: MIT
import Direct.Search
import Direct.Input

/- Fixed-fragment coverage from src/direct_count/coverage. Keep the
distribution of satisfied bridge clauses, then combine independent blocks
by mask union. Hidden witnesses can be collapsed locally only if each
bridge is fully visible. -/
namespace Direct.Coverage
open Lean Certify Search

abbrev Histogram := HashMap Nat Counts
abbrev Fragments := HashMap Int Nat

def add (h : Histogram) (k : Nat) (z : Counts) : Histogram :=
  let old := h.getD k zero
  h.insert k ⟨old.full+z.full,old.visible+z.visible,old.mass+z.mass⟩

def histogram (cfg : Config) (p : Part) (frags : Fragments) : Histogram := Id.run do
  let vs := p.vars.foldl Array.push #[]
  let mut idx : HashMap Nat Nat := {}
  let mut shown := 0
  for j in [:vs.size] do
    idx := idx.insert vs[j]! j
    if inProj cfg.shown vs[j]! then shown := shown + 2^j
  let mut seen : HashMap Nat Unit := {}
  let mut h : Histogram := {}
  for mask in [:2^vs.size] do
    if !p.rows.all (fun c => c.any fun x => mask.testBit (idx.getD x.natAbs 0) == decide (x>0)) then continue
    let image := mask &&& shown
    let fresh := !seen.contains image
    seen := seen.insert image ()
    let mut tag := 0
    let mut mass := if fresh then Gauss.one else Gauss.zero
    for j in [:vs.size] do
      let v := vs[j]!
      let b := mask.testBit j
      tag := tag ||| frags.getD (if b then (v:Int) else -(v:Int)) 0
      if fresh && cfg.weights.isSome then mass := mass * (literal cfg v b).mass
    h := add h tag ⟨1,if fresh then 1 else 0,mass⟩
  return h

structure Plan where
  parts : Array Part
  fragments : Fragments
  expire : Array Nat
  bridges : Nat

def plan (n : Nat) (rows : Rows) (cfg : Config) (width : Nat) : Option Plan := do
  let localRows := rows.filter fun c => c.length < width
  let inc := incidence localRows
  let mut parts := components cfg (localRows.foldl Array.push #[]) inc
  for v in [1:n+1] do
    if !inc.contains v then parts := parts.push ⟨[],[v],v⟩
  guard (parts.all fun p => p.vars.length ≤ 16)
  let mut owner := Array.replicate (n+1) parts.size
  for j in [:parts.size] do
    for v in parts[j]!.vars do owner := owner.set! v j
  let mut frags : Fragments := {}
  let mut ends := Array.replicate parts.size 0
  let mut count := 0
  for c in rows do
    if c.length < width then continue
    let x :: _ := c | none
    let first := owner[x.natAbs]!
    if c.all (fun a => owner[a.natAbs]! == first) then
      parts := parts.modify first (fun p => {p with rows := c :: p.rows})
      continue
    guard (count < 128 && c.all fun a => inProj cfg.shown a.natAbs)
    let bit := 2^count
    let mut last := 0
    for a in c do
      last := max last owner[a.natAbs]!
      frags := frags.insert a (frags.getD a 0 ||| bit)
    ends := ends.modify last (· ||| bit)
    count := count+1
  guard (count > 0)
  return ⟨parts,frags,ends,count⟩

def combine (p : Plan) (cfg : Config) (budget : Nat) : Option Counts := do
  let mut left := budget
  let mut states : Histogram := ({} : Histogram).insert 0 one
  for j in [:p.parts.size] do
    let block := p.parts[j]!
    let size := block.vars.length
    let cost := 2^size * (volume block.rows + size*3)
    guard (cost ≤ left)
    left := left-cost
    let h := histogram cfg block p.fragments
    let work := states.size*h.size
    guard (work ≤ left)
    left := left-work
    let stop := p.expire[j]!
    let mut next : Histogram := {}
    let entries := h.toList
    for (tag,z) in states.toList do
      for (t,w) in entries do
        let hit := tag ||| t
        if hit &&& stop != stop then continue
        next := add next (hit ^^^ stop) (product z w)
        guard (next.size ≤ 65536)
    if next.isEmpty then return zero
    states := next
  states.get? 0

def run (i : Input) (fuel : Nat) : Option Answer := do
  let price := 12*(i.vars+inputWork i+1)
  guard (i.vars ≤ 200000 && price < fuel)
  let rs ← normalize i
  if rs.any List.isEmpty then return ⟨0,0,.zero,1⟩
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let mut left := fuel
  let maxWidth := rs.foldl (fun w c => max w c.length) 0
  for width in [maxWidth,8,4,3,2] do
    if width < 2 || width > maxWidth then continue
    guard (price ≤ left)
    left := left-price
    let some p := plan i.vars rs cfg width | continue
    let a ← combine p cfg left
    match i.weights with
    | none => return ⟨a.full,a.visible,a.mass,1⟩
    | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
  none
end Direct.Coverage
