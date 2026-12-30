-- SPDX-License-Identifier: MIT
import Direct.Cut

/- Partial component composition following the Remainder path of
src/direct_count/composition/count.cpp. An unsuccessful local solve
leaves the entire original block in the new problem, including the
separating row of any failed bridge attempt. No partial answer is
published unless the remaining problem has also been counted. -/
namespace Direct.Remainder
open Certify Search

structure Plan where
  input : Input
  factor : Counts
  scale : Gauss
  denominator : Nat
  left : Nat
  components : Nat
  completed : Nat
  bridges : Nat
  free : Nat

def empty : Input := ⟨0,[],none,none⟩

def attempt (q : Cut.Local) (proper : Bool) (quota : Nat) (solve : Cut.Solver) :
    Option (Counts × Nat) := do
  let direct := if !proper then 0 else
    min 25000000 (if q.input.vars < 4 then quota else quota/2)
  if direct > 0 then
    if let some a := Cut.count solve q.input direct then return (a,0)
  guard (q.input.vars ≥ 4 && quota > direct)
  let r ← Cut.analyze q.input (quota-direct) solve
  let a := r.answer
  guard (a.denominator == 1 && a.projections ≤ a.models)
  return (⟨a.models,a.projections,a.numerator⟩,r.bridges)

def prepare (i : Input) (fuel : Nat) (localSolve : Cut.Solver) : Option Plan := do
  let m ← Inline.measure i fuel
  guard (32*i.vars+6*m.raw < fuel)
  let rows ← normalize i
  let size := volume rows
  let work := 32*i.vars + 58*size + 6*m.raw
  guard (size ≤ 1000000 && work < fuel)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  let den := (i.weights.map (fun w => w.total i.vars (inProj cfg.shown))).getD 1
  guard (den > 0)
  if rows.any List.isEmpty then return ⟨empty,zero,scale,den,fuel-work,0,0,0,0⟩
  let inc := incidence rows
  let parts := components cfg (rows.foldl Array.push #[]) inc
  let free := i.vars-inc.size
  let proper := parts.size > 1 || free > 0
  let quota := min 100000000 ((fuel-work)/2 / max 1 parts.size)
  let left := fuel-work-quota*parts.size
  let mut factor := outside cfg ((List.range i.vars).map (·+1)) {} inc
  let mut completed := 0
  let mut bridges := 0
  let mut unresolved := #[]
  let mut vars := #[]
  for p in parts do
    let q := Cut.localize cfg p []
    if let some (a,b) := attempt q proper quota localSolve then
      completed := completed+1
      bridges := bridges+b
      if a.full == 0 then return ⟨empty,zero,scale,den,left,parts.size,completed,bridges,free⟩
      factor := product factor a
    else
      for c in p.rows do unresolved := unresolved.push c
      for v in p.vars do vars := vars.push v
  guard (completed > 0 || free > 0 || rows.isEmpty)
  let rest := if unresolved.isEmpty then empty else
    (Cut.localize cfg ⟨unresolved.toList,vars.toList,0⟩ []).input
  return ⟨rest,factor,scale,den,left,parts.size,completed,bridges,free⟩

def finish (p : Plan) (a : Answer) : Option Answer := do
  guard (a.denominator > 0 && p.denominator > 0 && a.projections ≤ a.models)
  return ⟨p.factor.full*a.models,p.factor.visible*a.projections,
    p.scale*p.factor.mass*a.numerator,p.denominator*a.denominator⟩

def run (i : Input) (fuel : Nat) (localSolve fallback : Cut.Solver) : Option Answer := do
  let p ← prepare i fuel localSolve
  if p.input.vars == 0 then return ← finish p ⟨1,1,.one,1⟩
  let a ← fallback p.input p.left
  finish p a

end Direct.Remainder
