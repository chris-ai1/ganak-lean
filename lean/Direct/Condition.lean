-- SPDX-License-Identifier: MIT
import Direct.Run

/- The signed guard identity in direct_count/control/shared_guard.hpp.
Keep the whole variable universe in all three terms. Restrict guards
to visible coordinates so the two sides are also disjoint after projection. -/
namespace Direct.Condition
open Lean Certify Search

def selectGuard (rs : Rows) (shown : Option (Array Bool)) : List Int := Id.run do
  let mut freq : HashMap Int Nat := {}
  let mut peak := 0
  for c in rs do
    if c.length < 4 then continue
    for x in c do
      if !inProj shown x.natAbs then continue
      let k := 1+freq.findD x 0
      freq := freq.insert x k
      peak := max peak k
  if peak < 2 then return []
  let mut best := []
  for c in rs do
    if c.length < 4 then continue
    let mask := c.filter (fun x => freq.findD x 0 == peak)
    if mask.length > best.length then best := mask
  return best

def run (i : Input) (fuel : Nat) : Option Answer := do
  let work := 16*(inputWork i+i.vars+1)
  guard (i.vars ≤ 200000 && work < fuel)
  let rs ← normalize i
  let mask := selectGuard rs i.shown
  guard (mask.length ≥ 2)
  let membership := mask.foldl (fun (t : HashMap Int Unit) x => t.insert x ()) {}
  let rest := rs.filter fun c => (c.filter membership.contains).length < membership.size
  guard (rest.length < rs.length)
  let pins := mask.map (fun x => [-x])
  let (a,t) ← Shared.count i rest (fuel-work)
  let (b,u) ← Shared.count i (pins ++ rest) (fuel-work-t.used)
  let (c,_) ← Shared.count i (pins ++ rs) (fuel-work-t.used-u.used)
  guard (a.denominator == b.denominator && a.denominator == c.denominator)
  guard (b.models ≤ a.models && b.projections ≤ a.projections &&
         c.models ≤ b.models && c.projections ≤ b.projections)
  let z : Gauss := ⟨a.numerator.re-b.numerator.re+c.numerator.re,
                     a.numerator.im-b.numerator.im+c.numerator.im⟩
  return ⟨a.models-b.models+c.models,a.projections-b.projections+c.projections,z,a.denominator⟩
end Direct.Condition
