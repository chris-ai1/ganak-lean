-- SPDX-License-Identifier: MIT
import Direct.AnchorCore

namespace Direct.Transfer
open Anchor

structure Group where
  degree : Nat
  conflict : Vec
deriving Inhabited, Repr

abbrev Groups := Array Group

/-- Enumerate q-cliques once in increasing vertex order. The candidates
are common neighbors of every vertex already selected. -/
partial def lines (p : Problem) (chosen candidates : Vec) (found : Matrix) : M Matrix := do
  if chosen.size == p.q then
    guard (found.size < 1024)
    return found.push chosen
  pay (1+candidates.size)
  let mut out := found
  for i in [:candidates.size] do
    if chosen.size+candidates.size < p.q+i then break
    let x := candidates[i]!
    pay candidates.size
    let rest := (candidates.extract (i+1) candidates.size).filter (p.edge x)
    out ← lines p (chosen.push x) rest out
  return out

/-- Index cells by two transverse partitions. For rows in one group, all
off-axis conflicts must be exactly the same symmetric column relation.
Distinct groups must have no off-axis conflicts. -/
def layout (p : Problem) (rows cols : Matrix) : Option Groups := do
  let q := p.q
  let zero := Array.replicate q 0
  let mut col := Array.replicate p.m 0
  for j in [:q] do
    for v in cols[j]! do col := col.set! v j
  let mut cells := Array.replicate q zero
  for i in [:q] do
    for v in rows[i]! do cells := cells.modify i (·.set! col[v]! v)
  let mut links := Array.replicate q (Array.replicate q zero)
  for i in [:q] do
    for j in [:i] do
      let mut graph := zero
      for a in [:q] do
        for b in [:a] do
          let edge := p.edge cells[i]![a]! cells[j]![b]!
          guard (edge == p.edge cells[i]![b]! cells[j]![a]!)
          if edge then
            graph := graph.modify a (· ||| 2^b)
            graph := graph.modify b (· ||| 2^a)
      links := links.modify i (·.set! j graph)
      links := links.modify j (·.set! i graph)
  let mut groups : Groups := #[]
  let mut singles := 0
  let mut done := Array.replicate q false
  for i in [:q] do
    if done[i]! then continue
    let mut comp := #[i]
    done := done.set! i true
    for k in [:q] do
      if k ≥ comp.size then break
      for j in [:q] do
        if !done[j]! && links[comp[k]!]![j]! != zero then
          done := done.set! j true
          comp := comp.push j
    if comp.size == 1 then
      singles := singles+1
      continue
    guard (comp.size ≤ 4 && groups.size < 3)
    let pattern := links[i]![comp[1]!]!
    for j in comp do
      for k in comp do guard (j == k || links[j]![k]! == pattern)
    groups := groups.push ⟨comp.size,pattern⟩
  let extra := max (if groups.isEmpty then 2 else 0) ((singles+3)/4)
  guard (groups.size+extra ≤ 3)
  for i in [:extra] do
    let d := (singles+extra-i-1)/(extra-i)
    groups := groups.push ⟨d,zero⟩
    singles := singles-d
  for _ in [:3-groups.size] do groups := groups.push ⟨0,zero⟩
  return groups.qsort (fun x y => x.degree > y.degree)

partial def partitions (p : Problem) (through : Array Matrix) (rows cols : Matrix)
    (horizontal vertical : Vec) : M (Option Groups) := do
  if cols.size == p.q then
    pay (p.q^4)
    modify fun w => {w with layouts := w.layouts+1}
    return layout p rows cols
  let second := rows.size == p.q
  let owner := if second then vertical else horizontal
  pay p.m
  let some pivot := owner.findIdx? (· == 0) | failure
  for line in through[pivot]! do
    pay p.q
    if line.any (fun v => owner[v]! != 0) then continue
    if second then
      let seen := line.foldl (fun s v => s ||| 2^horizontal[v]!) 0
      if pop seen != p.q then continue
    let mut next := owner
    for v in line do next := next.set! v ((if second then cols else rows).size+1)
    let fit ← if second then partitions p through rows (cols.push line) horizontal next
              else partitions p through (rows.push line) cols next vertical
    if fit.isSome then return fit
  return none

def axes (p : Problem) : M Groups := do
  guard (p.q ≥ 3 && p.q ≤ 9 && p.m == p.q*p.q)
  let cliques ← lines p #[] (Array.range p.m) #[]
  let mut through := Array.replicate p.m #[]
  for c in cliques do
    for v in c do through := through.modify v (·.push c)
  let empty := Array.replicate p.m 0
  let some fit ← partitions p through #[] #[] empty empty | failure
  return fit

/-- Simultaneous automorphisms of all the column conflict graphs. -/
partial def automorphisms (groups : Groups) (perm : Vec) (avail : Nat)
    (out : Matrix) : M Matrix := do
  pay (1+pop avail)
  if avail == 0 then
    guard (out.size < 50000)
    return out.push perm
  let i := perm.size
  let mut found := out
  for v in [:avail.log2+1] do
    if !avail.testBit v then continue
    let mut ok := true
    for g in groups do
      for j in [:i] do
        if g.conflict[i]!.testBit j != g.conflict[v]!.testBit perm[j]! then
          ok := false
          break
      if !ok then break
    if ok then found ← automorphisms groups (perm.push v) (avail ^^^ 2^v) found
  return found

end Direct.Transfer
