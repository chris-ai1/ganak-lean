-- SPDX-License-Identifier: MIT
import Direct.ComponentSearch
import Direct.Precheck
open Direct Certify Precheck

def verifyComponent (i : Input) (o : ComponentSearch.Options) (label : String) : IO Shared.Stats := do
  let some (a,s) := ComponentSearch.runWith i budget o |
    throw <| IO.userError s!"unexpected decline {label}"
  check i (some a) label
  unless s.accepted ≤ s.dispatched && s.dispatched ≤ o.calls && s.allocated ≤ budget/2 &&
    s.afterDecision ≤ s.accepted && s.used ≤ budget && s.methods.foldl (fun k m => k+m.2) 0 == s.accepted do
    throw <| IO.userError s!"bad component accounting {repr s}"
  return s

def componentCases : IO Unit := do
  let q : ComponentSearch.Options := { search := Shared.raw, methods := ["tables"] }
  let disconnected := make 8 [[1,3],[2,4],[5,7],[-8]] 13
  let d ← verifyComponent disconnected q "components"
  unless d.splits > 0 && d.accepted == 3 && d.decisions == 0 do
    throw <| IO.userError s!"missing component counts {repr d}"
  let chain := make 8 [[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8]] 1
  let c ← verifyComponent chain q "branch"
  unless c.afterDecision > 0 && c.decisions > 0 do throw <| IO.userError "no post-branch dispatch"
  let f ← verifyComponent disconnected { q with methods := ["symmetry"] } "decline"
  unless f.accepted == 0 && f.dispatched > 0 do throw <| IO.userError "missing fallback"
  let t ← verifyComponent disconnected { q with calls := 1 } "single allowance"
  unless t.accepted == 1 do throw <| IO.userError "call cap"
  let u ← verifyComponent disconnected { q with calls := 0 } "disabled"
  unless u.allocated == 0 do throw <| IO.userError "disabled component work"
  let r ← verifyComponent chain { q with atRoot := true } "root"
  unless r.decisions == 0 && r.accepted == 1 do throw <| IO.userError "root attempt"
  unless (ComponentSearch.runWith chain budget { q with methods := ["unknown"] }).isNone do
    throw <| IO.userError "invalid method"
  let policy : Shared.ComponentDispatch := {
    solve := fun _ _ _ => some (Search.zero,"unreachable")
    atRoot := true
    allowance := budget/2 }
  let some rows := Search.normalize chain | throw <| IO.userError "invalid chain"
  let some (answer,stats,some _) := Shared.execute { chain with weights := none } rows budget
    (record := true) (policy := some policy) | throw <| IO.userError "diagram build"
  check { chain with weights := none } (some answer) "diagram"
  unless stats.dispatched == 0 do throw <| IO.userError "count-only result in diagram"
  IO.println (ComponentSearch.describe c)

def main (args : List String) : IO Unit := do
  componentCases
  let count := arg args 0 512
  let mut called := 0
  let mut accepted := 0
  let mut nested := 0
  for seed in [1:count+1] do
    let n := 5+seed%5
    let extra := if seed%3 == 0 then [[1,2],[3,4]] else [[1,2],[2,3],[3,4],[4,5]]
    let input := make n (extra ++ randomRows n (next seed)) seed
    let i := if seed%5 == 0 then { input with weights := none, proj := none } else input
    let methods := #[["tables"],["bdd"],["joins","domain"],["add"],["affine","finite"],["symmetry"]][seed%6]!
    let opts : Shared.Options := { Shared.raw with deferJump := seed%2 == 0, indexed := seed%3 != 0, entries := seed%7 }
    let s ← verifyComponent i { search := opts, methods, calls := seed%8, atRoot := seed%11 == 0 } s!"seed {seed}"
    called := called+s.dispatched
    accepted := accepted+s.accepted
    nested := nested+s.afterDecision
  IO.println s!"{count} random component checks, {called} attempts, {accepted} accepted, {nested} after decisions"
