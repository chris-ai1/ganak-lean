-- SPDX-License-Identifier: MIT
import Direct.Compact

/- Projected Hamming bands and threshold interfaces. A complete family
of k-subsets proves a bound on the number of true shown variables.
Prefixes with identical residual clauses share the same hidden count.
An obligation can be activated by several distinct visible assignments. -/
namespace Direct.ProjectionRange
open Lean Certify Search

def binomial (n k : Nat) : Nat := Id.run do
  let mut a := 1
  for j in [:min k (n-k)] do a := a*(n-j)/(j+1)
  return a

def bounds (vs : Array Nat) (rs : Rows) : Option (Nat × Nat) := do
  let rep ← Preprocess.aliases rs
  let mut back : HashMap Nat Int := {}
  for v in vs do
    let x := rep.findD v v
    guard (!back.contains x.natAbs)
    back := back.insert x.natAbs (if x > 0 then (v:Int) else -(v:Int))
  let mut groups : HashMap (Bool × Nat) (HashMap (List Nat) Unit) := {}
  for c in Compact.rewrite rs rep do
    if c.isEmpty || c.any (fun x => !back.contains x.natAbs) then continue
    let lits := c.map fun x => (back.findD x.natAbs 0) * (if x > 0 then 1 else -1)
    let pos := decide (lits.headD 0 > 0)
    if !lits.all (fun x => decide (x > 0) == pos) then continue
    let key := (pos,c.length)
    let scope := ((lits.foldl Array.push #[]).map Int.natAbs).qsort (· < ·)
    groups := groups.insert key ((groups.findD key {}).insert scope.toList ())
  let mut lo := 0
  let mut hi := vs.size
  for ((pos,k),g) in groups.toList do
    if g.size != binomial vs.size k then continue
    if pos then lo := max lo (vs.size-k+1)
    else hi := min hi (k-1)
  guard (lo > 0 || hi < vs.size)
  return (lo,hi)

abbrev Keys := HashMap (Rows × Nat) Counts

def step (cfg : Config) (states : Keys) (v remaining lo hi fuel : Nat)
    (band : Bool) : Option (Keys × Nat) := do
  let mut out : Keys := {}
  let mut left := fuel
  let mut memory := 0
  for ((rs,d),a) in states.toList do
    let cost := 8*volume rs
    guard (cost ≤ left)
    left := left-cost
    for bit in [false,true] do
      let k := d + if band && bit then 1 else 0
      if k > hi || k+remaining < lo then continue
      let rows := restrictRows rs (({} : Search.Trail).insert v bit)
      if rows.any List.isEmpty then continue
      let q := Reduce.deduplicate rows
      let z := product a (literal cfg v bit)
      let old := out.findD (q,k) zero
      if old.visible == 0 then memory := memory+volume q
      guard (memory ≤ 1000000 && out.size < 65536)
      out := out.insert (q,k) ⟨z.full+old.full,z.visible+old.visible,z.mass+old.mass⟩
  return (out,left)

/-- Count each residual once. Its number of witnesses scales only the
full count, while its existence admits the entire visible price sum. -/
def finish (states : Keys) (hidden : List Nat) (fuel : Nat) : Option Counts := do
  let mut e : Engine := { fuel }
  let mut total := zero
  for ((rs,_),z) in states.toList do
    guard (hidden.length < e.fuel)
    let (a,t) ← visit ⟨none,none⟩ (min 1024 (2*hidden.length+2)) rs hidden
      {e with fuel := e.fuel-hidden.length}
    e := t
    if a.full != 0 then
      total := ⟨total.full+z.full*a.full,total.visible+z.visible,total.mass+z.mass⟩
  return total

def runWith (band : Bool) (i : Input) (fuel : Nat) : Option Answer := do
  let work := 20*(i.vars+inputWork i+1)
  guard (i.proj.isSome && i.vars ≤ 200000 && work < fuel)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let rs ← normalize i
  if rs.any List.isEmpty then return ⟨0,0,.zero,1⟩
  let mut visible := #[]
  let mut hidden := #[]
  for v in [1:i.vars+1] do
    if inProj cfg.shown v then visible := visible.push v
    else hidden := hidden.push v
  guard (visible.size ≤ 1024)
  let (lo,hi) ← if band then bounds visible rs else some (0,visible.size)
  let mut states : Keys := ({} : Keys).insert (rs,0) one
  let mut left := fuel-work
  for k in [:visible.size] do
    let (t,r) ← step cfg states visible[k]! (visible.size-k-1) lo hi left band
    if t.isEmpty then return ⟨0,0,.zero,1⟩
    states := t
    left := r
  let a ← finish states hidden.toList left
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
end Direct.ProjectionRange
