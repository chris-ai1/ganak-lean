-- SPDX-License-Identifier: MIT
import Direct.QuadraticSolve

namespace Direct.Quadratic
open Lean Certify Search

/-- Inclusion-exclusion ranges over failed disjunctions. Nonconstant
prices introduce disjoint cases on their observed functions. Each case
still uses the quadratic solver, including cases with price zero. -/
def evaluate (i : Input) (prog : Circuit.Program) (s : System) :
    Option (Counts × Stats × Nat) := do
  let n := prog.roots.size
  guard (s.disjunctions.length ≤ 16)
  -- A zero marker requests exact image enumeration when a uniform
  -- fiber is unproved. Each possible observation tuple contributes its
  -- full number of extensions, but at most one copy of its price.
  let fiber := if prog.injective then 1 else (uniformFiber n s prog.observe).getD 0
  let mut base := Gauss.one
  let mut prices : Array (Poly × Gauss × Gauss) := #[]
  for v in prog.observe do
    let a := (i.weights.map (fun w => w.weights v false)).getD Gauss.one
    let b := (i.weights.map (fun w => w.weights v true)).getD Gauss.one
    if fiber > 0 && a == b then base := base*a
    else prices := prices.push (s.signals[v]!,a,b)
  let disj := s.disjunctions.toArray
  guard (disj.size + prices.size ≤ 16)
  let mut st : Stats := {left := s.left}
  let mut full := 0
  let mut visible := 0
  let mut mass := Gauss.zero
  for value in [:2^prices.size] do
    let mut fixed := s.equations
    let mut weight := base
    for j in [:prices.size] do
      let (p,a,b) := prices[j]!
      if value.testBit j then
        weight := weight*b
        fixed := complement p :: fixed
      else
        weight := weight*a
        fixed := p :: fixed
    let mut sum : Int := 0
    for mask in [:2^disj.size] do
      let mut eqs := fixed
      let mut neg := false
      for j in [:disj.size] do
        if mask.testBit j then
          neg := !neg
          eqs := disj[j]! ++ eqs
      let (cnt,stats) ← intersection n eqs st
      st := stats
      sum := if neg then sum-cnt else sum+cnt
    guard (sum ≥ 0 && (fiber == 0 || sum.toNat % fiber == 0))
    let projected := if fiber == 0 then min 1 sum.toNat else sum.toNat/fiber
    full := full+sum.toNat
    visible := visible+projected
    mass := mass + weight * ⟨projected,0⟩
  return (product prog.scalar ⟨full,visible,mass⟩,st,fiber)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.vars ≤ 8192 && i.cnf.length ≤ 65536 && i.vars < fuel)
  guard ((i.proj.getD []).all (fun v => 0 < v && v ≤ i.vars))
  let raw := inputWork i
  let setup := 32*(i.vars+raw+1)
  guard (raw ≤ 1000000 && setup < fuel)
  let rows ← normalize i
  let fallback : Circuit.Plan := ⟨#[], (Array.range i.vars).map (·+1), rows⟩
  let plan := (Circuit.compile i.vars rows).getD fallback
  let prog := Circuit.prepare i plan
  guard (prog.roots.size ≤ 2048)
  let s ← lift i rows plan prog (fuel-setup)
  guard (s.pairs > 0)
  let (a,st,fiber) ← evaluate i prog s
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  let den := (i.weights.map (fun w => w.total i.vars (inProj i.shown))).getD 1
  guard (den > 0)
  let ans : Answer := ⟨a.full,a.visible,scale*a.mass,den⟩
  let projection := if fiber == 0 then "projection=images" else s!"fiber={fiber}"
  let trace := s!"quadratic roots={prog.roots.size} gates={prog.steps.length} pairs={s.pairs} expanded={s.expanded} equations={s.equations.length} disjunctions={s.disjunctions.length} systems={st.systems} rank={st.maxRank} walsh={st.sums} indicators={st.indicators} {projection} work={fuel-st.left}"
  return (ans,trace)

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst

end Direct.Quadratic
