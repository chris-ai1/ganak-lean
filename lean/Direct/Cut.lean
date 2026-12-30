-- SPDX-License-Identifier: MIT
import Direct.Inline

/- Composition across a disjunction connecting independent subformulas.
An image is excluded only when it has no satisfying trigger witness.
Subtracting the images of assignments falsifying the bridge would be
wrong because an image may have both sorts of hidden witnesses. -/
namespace Direct.Cut
open Lean Certify Search

abbrev Solver := Input → Nat → Option Answer

structure Local where
  input : Input
  trigger : List Lit

structure Result where
  answer : Answer
  bridges : Nat
  components : Nat := 0
  inlined : Nat := 0

def localize (cfg : Config) (p : Part) (bridge : List Int) : Local := Id.run do
  let mut ids : HashMap Nat Nat := {}
  let mut visible := #[]
  let mut num : Array (Gauss × Gauss) := #[(.one,.one)]
  let mut weighted := false
  for v in p.vars do
    let j := num.size
    ids := ids.insert v j
    let mut hi := Gauss.one
    let mut lo := Gauss.one
    if inProj cfg.shown v then
      visible := visible.push j
      if let some w := cfg.weights then
        hi := w.weights v true
        lo := w.weights v false
    num := num.push (hi,lo)
    if hi != Gauss.one || lo != Gauss.one then weighted := true
  let n := num.size-1
  let litOf := fun x : Int => (⟨ids.getD x.natAbs 0,decide (x>0)⟩ : Lit)
  let cnf := p.rows.map (fun r => r.map litOf)
  let trigger := (bridge.filter (fun x => ids.contains x.natAbs)).map litOf
  let proj := if visible.size == n then none else some visible.toList
  let weights := if weighted then some ({num, den := Array.replicate num.size 1} : Weighting) else none
  return ⟨{vars := n,cnf,proj,weights},trigger⟩

def count (solve : Solver) (i : Input) (fuel : Nat) : Option Counts := do
  guard (fuel > 0)
  let a ← solve i fuel
  guard (a.denominator == 1 && a.projections ≤ a.models)
  return ⟨a.models,a.projections,a.numerator⟩

def subtract (a b : Counts) : Option Counts := do
  guard (b.full ≤ a.full && b.visible ≤ a.visible)
  return ⟨a.full-b.full,a.visible-b.visible,
    ⟨a.mass.re-b.mass.re,a.mass.im-b.mass.im⟩⟩

structure Split where
  parts : Array Part
  triggers : Array (List Int)

/-- Remove a prospective separator. Variables seen only in the bridge
become their own unconstrained subproblems and still carry their prices. -/
def split (cfg : Config) (other : Rows) (bridge : List Int) : Option Split := do
  let inc := incidence other
  let mut parts := components cfg (other.foldl Array.push #[]) inc
  let mut ids : HashMap Nat Nat := {}
  for j in [:parts.size] do
    for v in parts[j]!.vars do ids := ids.insert v j
  for x in bridge do
    let v := x.natAbs
    if !ids.contains v then
      ids := ids.insert v parts.size
      parts := parts.push ⟨[],[v],v⟩
  let mut triggers : Array (List Int) := Array.replicate parts.size []
  let mut hits := 0
  for x in bridge do
    let j := ids.getD x.natAbs 0
    let xs := triggers[j]!
    if xs.isEmpty then hits := hits+1
    triggers := triggers.set! j (x :: xs)
  guard (hits ≥ 2)
  return ⟨parts,triggers⟩

def compose (cfg : Config) (s : Split) (fuel : Nat) (solve : Solver) : Option Counts := do
  let quota := fuel / (2*s.parts.size)
  guard (quota > 0)
  let mut total := one
  let mut excluded := one
  for j in [:s.parts.size] do
    let q := localize cfg s.parts[j]! s.triggers[j]!
    let a ← count solve q.input quota
    if a.full == 0 then return zero
    total := product total a
    if q.trigger.isEmpty then
      excluded := product excluded a
    else
      let hit ← count solve { q.input with cnf := q.trigger :: q.input.cnf } quota
      let missing ← subtract a hit
      excluded := product excluded missing
  subtract total excluded

def ranked (rows : Rows) : Array (Nat × Nat) := Id.run do
  let mut ids := #[]
  let mut j := 0
  for c in rows do
    if c.length ≥ 2 then ids := ids.push (j,c.length)
    j := j+1
  return ids.qsort (fun a b => a.2 > b.2 || a.2 == b.2 && a.1 < b.1)

def measured (i : Input) (fuel : Nat) (solve : Solver) : Option Result := do
  let m ← Inline.measure i fuel
  let raw := 6*m.raw+32*i.vars
  guard (raw < fuel)
  let rows ← normalize i
  let size := volume rows
  let base := raw+24*size
  guard (size ≤ 1000000 && base < fuel)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  let den := (i.weights.map (fun w => w.total i.vars (inProj cfg.shown))).getD 1
  guard (den > 0)
  if rows.any List.isEmpty then return ⟨⟨0,0,.zero,den⟩,0,0,0⟩
  let inc := incidence rows
  let factor := outside cfg ((List.range i.vars).map (·+1)) {} inc
  let candidates := ranked rows
  let mut left := fuel-base
  let price := 32*size
  for k in [:min 64 candidates.size] do
    if price > left/2 then break
    left := left-price
    let j := candidates[k]!.1
    let some bridge := rows[j]? | continue
    let mut other := #[]
    let mut pos := 0
    for c in rows do
      if pos != j then other := other.push c
      pos := pos+1
    let some s := split cfg other.toList bridge | continue
    let a ← compose cfg s left solve
    let z := product factor a
    return ⟨⟨z.full,z.visible,scale*z.mass,den⟩,1,s.parts.size,0⟩
  none

def analyze (i : Input) (fuel : Nat) (solve : Solver) : Option Result := do
  let trial := fuel/2
  if let some r := measured i trial solve then return r
  let p ← Inline.prepare i (fuel-trial)
  let r ← measured p.input p.left solve
  return { r with inlined := p.removed }

def run (i : Input) (fuel : Nat) (solve : Solver) : Option Answer :=
  (analyze i fuel solve).map (·.answer)

end Direct.Cut
