-- SPDX-License-Identifier: MIT
import Direct.Preprocess
import Direct.Reduce

namespace Direct.Backbone
open Lean Search

/-- Bounded SAT query. Outer none means incomplete search. Inner none
is produced only after both children of every unresolved branch have
been exhausted. Unassigned coordinates of a witness default to false. -/
def query (rows : Rows) (fuel : Nat) :
    Option (Option Search.Trail × Nat) := do
  let mut stack : List (Rows × Search.Trail) := [(rows,{})]
  let mut left := fuel
  for _ in [:fuel+1] do
    let (rs,t) :: rest := stack | return (none,left)
    stack := rest
    let (answer,k) ← Reduce.closure rs left
    left := k
    let some (active,fixed) := answer | continue
    let mut model := t
    for (v,b) in fixed.toList do model := model.insert v b
    if active.isEmpty then return (some model,left)
    let x :: _ := active.head! | continue
    stack := ([x] :: active,model) :: ([-x] :: active,model) :: stack
  none

def run (n : Nat) (rows : Rows) (fuel : Nat) : Option Preprocess.Result := do
  let size := volume rows
  guard (size ≤ 500000 && 2*size < fuel)
  guard (rows.all fun c => c.all fun x => 0 < x.natAbs && x.natAbs ≤ n)
  let (first,left₀) ← query rows (fuel-2*size)
  let some model := first | return ⟨[[]],fuel-left₀,{}⟩
  let mut left := left₀
  let mut pending := (incidence rows).toList.map Prod.fst
  let mut units := []
  let mut probes := 0
  for _ in [:min n 1024] do
    let v :: rest := pending | break
    pending := rest
    let b := model.findD v false
    let x := if b then (v : Int) else -(v : Int)
    let quota := min 250000 left
    if quota < 7*size then break
    probes := probes+1
    let some (answer,k) := query ([-x] :: units ++ rows) quota |
      left := left-quota
      break
    left := left-quota+k
    match answer with
    | none => units := [x] :: units
    | some witness =>
      pending := pending.filter fun w => model.findD w false == witness.findD w false
  return ⟨units ++ rows,fuel-left,{units := units.length,probes}⟩

end Direct.Backbone
