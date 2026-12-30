-- SPDX-License-Identifier: MIT
import Direct.Anchor

open Direct Anchor Certify

/-- Independent oracle. Enumerate named bijections and, for each isolated
rule, enumerate legal subsets explicitly instead of using a formula. -/
partial def brute (q : Nat) (rules : Rules) (named : Vec) : Nat := Id.run do
  if named.size < q then
    let mut total := 0
    for i in [:q] do
      if !named.contains i then total := total+brute q rules (named.push i)
    return total
  let mut z := 1
  for r in rules do
    let mut count := 0
    for mask in [1:2^q] do
      if mask &&& r.slots != mask then continue
      if r.mode == .fixed && mask != r.slots then continue
      if r.mode == .single && mask &&& (mask-1) != 0 then continue
      if (Array.range q).any (fun j => mask.testBit j && r.eligible.testBit named[j]!) then
        count := count+1
    z := z*count
  return z

def main : IO Unit := do
  let mut s := 9647
  let mut checked := 0
  for q in [2:6] do
    for k in [:40] do
      let mut rules : Rules := #[]
      for j in [:k%5] do
        s := (s*1664525+1013904223)%4294967296
        let slots := (s/32)%full q + 1
        let eligible := (s/2048)%(2^q)
        let mode : Mode := #[.fixed,.single,.subset][(s+j)%3]!
        rules := rules.push ⟨slots,eligible,mode⟩
      let some (z,_) := (permutations q rules).run {left := 10000000} |
        throw <| IO.userError "unexpected pricing decline"
      let want := brute q rules #[]
      unless z == want do throw <| IO.userError s!"q={q} {repr rules} got {z} vs {want}"
      checked := checked+1
  let restrictions : Rules := #[⟨1,1,.fixed⟩,⟨2,full 64-2,.fixed⟩]
  let some (n,_) := (permutations 64 restrictions).run {left := 5000000} |
    throw <| IO.userError "large interchangeable class"
  unless n == 62 * fact 62 do throw <| IO.userError "wrong label multiplicity"
  let rows : Search.Rows := [[1,2,3], [4,5,6], [7,8,9], [10,11,12],
      [-1,-4],[-2,-5],[-3,-6],[-1,-7],[-2,-8],[-3,-9],
      [-4,-7],[-5,-8],[-6,-9],[-1,-10],[-2,-11],[-3,-12]]
  let cnf := rows.map fun c => c.map fun x => (⟨x.natAbs,decide (x > 0)⟩ : Lit)
  let i : Input := {vars := 12,cnf := cnf}
  let some (a,info) := Anchor.count i 1000000 | throw <| IO.userError "layer decline"
  unless a.models == 18 do throw <| IO.userError s!"optional subset count {a.models}"
  IO.println info
  IO.println s!"Anchor passed {checked} exhaustive pricing comparisons and the 64-label boundary"
