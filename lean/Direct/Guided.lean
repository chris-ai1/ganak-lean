import Direct.Shared
import Direct.Preprocess
namespace Direct.Guided
open Certify

/-- Root-only feasibility probe. Its implications join the formula used
by the independent component counter. A failed probe changes no rows. -/
def run (i : Input) (fuel : Nat) (prep := true) (learn := true) : Option Answer := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let mut rs ← Search.normalize i
  let mut left := fuel
  if prep then
    let cap := min 5000000 (left/4)
    if let some r := Preprocess.run i.vars rs cap then
      rs := r.rows
      left := left-r.used
    else left := left-cap
  if learn then
    let cap := min 1000000 (left/4)
    if let some r := Jump.run i.vars rs cap then
      if !r.sat then return ⟨0,0,.zero,1⟩
      rs := r.learned ++ rs
      left := left-r.used
    else left := left-cap
  let cfg := (⟨i.shown,i.weights⟩ : Search.Config)
  let (a,_) ← Search.visit cfg (min 1024 (2*i.vars+2)) rs ((List.range i.vars).map (·+1)) { fuel := left }
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
end Direct.Guided
