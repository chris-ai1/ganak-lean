-- SPDX-License-Identifier: MIT
import Direct.AnchorPerm
import Direct.AnchorDecode

namespace Direct.Anchor
open Lean Certify

structure Anchors where
  chosen : Vec
  single : Array Bool
deriving Inhabited

/-- A q-clique of nonempty pairwise disjoint sets consumes all q labels.
Use the first clique to fix abstract slots, and record all the singleton
rows established by the other cliques. -/
def anchors (p : Problem) : M Anchors := do
  let order := (Array.range p.m).qsort fun a b =>
    p.adj[a]!.size > p.adj[b]!.size || (p.adj[a]!.size == p.adj[b]!.size && a < b)
  let mut chosen := #[]
  let mut single := Array.replicate p.m p.exact
  for v in order do
    if (single[v]! && !chosen.isEmpty) || p.adj[v]!.size+1 < p.q then continue
    pay (1+p.m*p.q)
    let mut group := #[v]
    for u in order do
      if group.all (p.edge u) then group := group.push u
      if group.size == p.q then break
    if group.size == p.q then
      if chosen.isEmpty then chosen := group
      for u in group do single := single.set! u true
  guard (chosen.size == p.q && p.pins.all fun x => single[x]!)
  return ⟨chosen,single⟩

abbrev Poly := HashMap Rules Nat

def addTerm (out : Poly) (a b : Rules) (z : Nat) : M Poly := do
  pay (1+a.size+b.size)
  let key := (a ++ b).qsort (fun x y => compare x y == .lt)
  let dst := out.insert key (out.getD key 0 + z)
  guard (dst.size ≤ 4096)
  modify fun s => {s with peakTerms := max s.peakTerms dst.size}
  return dst

def rank (p : Problem) (a : Anchors) (d : Vec) (v : Nat) : Nat :=
  let width := pop d[v]!
  let choices := if a.single[v]! then width else full (min width 20)
  choices*(p.m+1) + (p.m-p.adj[v]!.size)

def propagate (p : Problem) (domains : Vec) : M (Option (Vec × Rules)) := do
  pay p.m
  let mut d := domains
  let all := full p.q
  let mut rules : Rules := #[]
  let mut units := (Array.range p.m).filter fun i => pop d[i]! == 1
  for k in [:p.m] do
    if k ≥ units.size then break
    let u := units[k]!
    let slot := d[u]!
    d := d.set! u 0
    if p.eligible[u]! != all then rules := rules.push ⟨slot,p.eligible[u]!,.fixed⟩
    pay p.adj[u]!.size
    for v in p.adj[u]! do
      if d[v]! &&& slot == 0 then continue
      let left := d[v]! ^^^ slot
      if left == 0 then return none
      d := d.set! v left
      if pop left == 1 then units := units.push v
  return some (d,rules)

def components (p : Problem) (a : Anchors) (d : Vec) (initial : Rules) :
    M (Matrix × Rules × Nat) := do
  let mut rules := initial
  let mut factor := 1
  let all := full p.q
  let mut seen := Array.replicate p.m false
  let mut parts := #[]
  for i in [:p.m] do
    if d[i]! == 0 || seen[i]! then continue
    let mut part := #[i]
    seen := seen.set! i true
    for j in [:p.m] do
      if j ≥ part.size then break
      let u := part[j]!
      pay (1+p.adj[u]!.size)
      for v in p.adj[u]! do
        if !seen[v]! && d[u]! &&& d[v]! != 0 then
          part := part.push v
          seen := seen.set! v true
    if part.size > 1 then parts := parts.push part
    else
      let r : Rule := ⟨d[i]!,p.eligible[i]!,if a.single[i]! then .single else .subset⟩
      if r.eligible == all then factor := factor*r.mass (pop r.slots)
      else rules := rules.push r
  if parts.size > 1 then modify fun w => {w with splits := w.splits+1}
  return (parts,rules,factor)

mutual
/-- Residual components have independent slot choices but share names.
Multiply polynomials of outstanding eligibility tests, then price only
after the name restrictions from every component are collected. -/
partial def solve (p : Problem) (a : Anchors) (domains : Vec) : M Poly := do
  let some (d,initial) ← propagate p domains | return {}
  let (parts,rules,factor) ← components p a d initial
  let mut result ← addTerm {} rules #[] factor
  for part in parts do
    let terms ← branch p a d part
    if terms.isEmpty then return {}
    let mut prod : Poly := {}
    for (x,u) in result.toList do
      for (y,v) in terms.toList do prod ← addTerm prod x y (u*v)
    result := prod
  return result

partial def branch (p : Problem) (a : Anchors) (d part : Vec) : M Poly := do
  let all := full p.q
  let mut here := Array.replicate p.m 0
  let mut pivot := part[0]!
  for v in part do
    here := here.set! v d[v]!
    if rank p a d v < rank p a d pivot then pivot := v
  let slots := here[pivot]!
  here := here.set! pivot 0
  let single := a.single[pivot]!
  let width := pop slots
  guard (single || width ≤ 16)
  let mut terms : Poly := {}
  let mut t := slots
  for _ in [:if single then width else full width] do
    pay (1+p.m+p.adj[pivot]!.size)
    modify fun w => {w with branches := w.branches+1}
    let smaller := t &&& (t-1)
    let selected := if single then t ^^^ smaller else t
    t := if single then smaller else (t-1) &&& slots
    let mut next := here
    let mut valid := true
    for v in p.adj[pivot]! do
      if next[v]! == 0 then continue
      let left := next[v]! &&& (all ^^^ selected)
      if left == 0 then
        valid := false
        break
      next := next.set! v left
    if !valid then continue
    let fixed : Rules := if p.eligible[pivot]! == all then #[] else
      #[⟨selected,p.eligible[pivot]!,.fixed⟩]
    for (term,z) in (← solve p a next).toList do terms ← addTerm terms fixed term z
  return terms
end

def evaluate (p : Problem) : M (Nat × String) := do
  let a ← anchors p
  let mut d := Array.replicate p.m (full p.q)
  for j in [:p.q] do d := d.set! a.chosen[j]! (2^j)
  let terms ← solve p a d
  let mut total := 0
  for (rules,z) in terms.toList do total := total+z*(← permutations p.q rules)
  let w ← get
  let singles := (a.single.filter id).size
  return (total,s!"anchor {p.kind} rows={p.m} labels={p.q} singles={singles} branches={w.branches} splits={w.splits} terms={w.peakTerms} states={w.peakStates}")

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let limit := min fuel 80000000
  let (some p,w) ← (decode i).run {left := limit} | return (answer 0,"anchor contradictory units")
  let ((n,detail),s) ← (evaluate p).run w
  return (answer n,s!"{detail} work={limit-s.left}")

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst

end Direct.Anchor
