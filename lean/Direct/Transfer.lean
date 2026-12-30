-- SPDX-License-Identifier: MIT
import Direct.AnchorPerm
import Direct.AnchorDecode
import Direct.TransferFactors

namespace Direct.Transfer
open Anchor Certify

structure Plan where
  q : Nat
  groups : Groups
  perms : Matrix
  masks : Matrix
deriving Inhabited

def least (x : Nat) := (x ^^^ (x &&& (x-1))).log2
def maskRank (x : Nat) := least x * 512 + x

def rename (x : Nat) (perm : Vec) : Nat := Id.run do
  let mut image := 0
  for i in [:perm.size] do
    if x.testBit i then image := image ||| 2^perm[i]!
  return image

/-- Count a histogram only if it is canonical under the whole column
group. Even a permutation interchanging different neighborhoods may
stabilize the sorted histogram. Repeated neighborhoods also reduce the
number of ways of assigning distinct symbol names. -/
def price (p : Plan) (symbols : Vec) : M Nat := do
  let key := symbols.map maskRank
  let mut stabilizer := 0
  for perm in p.perms do
    pay p.q
    let image := (symbols.map fun x => maskRank (rename x perm)).qsort (· < ·)
    if image == key then
      stabilizer := stabilizer+1
      continue
    for i in [:p.q] do
      if image[i]! < key[i]! then return 0
      if image[i]! > key[i]! then break
  guard (stabilizer > 0 && p.perms.size % stabilizer == 0)
  modify fun s => {s with orbits := s.orbits+1}
  let mut names := fact p.q
  let mut copies := 1
  for j in [1:p.q] do
    if symbols[j]! == symbols[j-1]! then
      copies := copies+1
      names := names/copies
    else copies := 1
  let first := transpose symbols
  let b := p.groups[1]!
  let rest ← complete b p.groups[2]! first #[] #[] (Array.replicate b.degree 0)
  return (← plain first)*rest*names*(p.perms.size/stabilizer)

/-- Build an unordered multiset of label neighborhoods. The next mask
must include the first unsaturated column. A symmetry fixing all earlier
masks and decreasing the next mask disproves canonicality immediately. -/
partial def visit (p : Plan) (symbols degrees : Vec) (saturated : Nat)
    (fixed : Matrix) : M Nat := do
  pay 1
  if symbols.size == p.q then return ← price p symbols
  let pivot := least (full p.q ^^^ saturated)
  pay p.masks[pivot]!.size
  let mut total := 0
  for mask in p.masks[pivot]! do
    if mask &&& saturated != 0 then continue
    if !symbols.isEmpty && maskRank mask < maskRank symbols[symbols.size-1]! then continue
    let mut next := #[]
    for perm in fixed do
      pay 1
      let image := rename mask perm
      if maskRank image < maskRank mask then
        next := #[]
        break
      if image == mask then next := next.push perm
    if next.isEmpty then continue
    let mut filled := saturated
    let mut degree := degrees
    for i in [:p.q] do
      if mask.testBit i then
        degree := degree.modify i (·+1)
        if degree[i]! == p.groups[0]!.degree then filled := filled ||| 2^i
    total := total+(← visit p (symbols.push mask) degree filled next)
  return total

def reorder (q : Nat) (groups : Groups) : Groups := Id.run do
  let mut order := #[]
  let mut named := 0
  for _ in [:q] do
    let mut best := 0
    let mut chosen := 0
    for i in [:q] do
      if named.testBit i then continue
      let score := groups.foldl (fun n g => n + pop (g.conflict[i]! &&& named)) 1
      if score > best then
        best := score
        chosen := i
    order := order.push chosen
    named := named ||| 2^chosen
  let mut result : Groups := #[]
  for g in groups do
    let mut pattern := Array.replicate q 0
    for i in [:q] do
      for j in [:q] do
        if g.conflict[order[i]!]!.testBit order[j]! then pattern := pattern.modify i (· ||| 2^j)
    result := result.push ⟨g.degree,pattern⟩
  return result

def evaluate (p : Problem) : M (Nat × String) := do
  let q := p.q
  let groups := reorder q (← axes p)
  let mut pinned := #[]
  let mut rules : Rules := #[]
  for i in [:p.m] do
    if p.eligible[i]! == full q then continue
    guard (pinned.all (p.edge i))
    if pinned.size == q then return (0,"transfer overfull clique")
    rules := rules.push ⟨2^pinned.size,p.eligible[i]!,.fixed⟩
    pinned := pinned.push i
  let valid ← permutations q rules
  let info := s!"transfer {p.kind} order={q} degrees={groups[0]!.degree},{groups[1]!.degree},{groups[2]!.degree} valid={valid}"
  if valid == 0 then return (0,info)
  let perms ← automorphisms groups #[] (full q) #[]
  let a := groups[0]!
  let mut masks := Array.replicate q #[]
  for bits in [1:2^q] do
    if pop bits != a.degree then continue
    let mut ok := true
    for j in [:q] do
      if bits.testBit j && a.conflict[j]! &&& bits != 0 then
        ok := false
        break
    if ok then masks := masks.modify (least bits) (·.push bits)
  let total ← visit ⟨q,groups,perms,masks⟩ #[] (Array.replicate q 0) 0 perms
  -- Every assignment uses all q names, and all restricted cells are
  -- mutually adjacent. The same number of renamings works in each orbit.
  guard (total % fact q == 0)
  let w ← get
  return (total/fact q*valid,s!"{info} layouts={w.layouts} symmetries={perms.size} orbits={w.orbits} factors={w.factors.size}")

/-- An explicit Latin product may admit any one of its three coordinates
as the label axis. Only use an axis for which the restricted cells must
have distinct names. This condition is rechecked when pricing the rules. -/
def distinctPins (p : Problem) : Bool := Id.run do
  let mut seen := 0
  for i in [:p.m] do
    if p.eligible[i]! == full p.q then continue
    if p.edges[i]! &&& seen != seen then return false
    seen := seen ||| 2^i
  return true

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let decodeLimit := min fuel 80000000
  let (some p,w) ← (decodeFor i distinctPins).run {left := decodeLimit} | return (answer 0,"transfer contradictory units")
  let spent := decodeLimit-w.left
  let limit := min (fuel-spent) 400000000
  let ((n,detail),s) ← (evaluate p).run {w with left := limit}
  return (answer n,s!"{detail} work={spent+limit-s.left}")

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst

end Direct.Transfer
