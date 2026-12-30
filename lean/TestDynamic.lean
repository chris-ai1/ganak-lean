-- SPDX-License-Identifier: MIT
import Direct.Dynamic

/- lake env lean --run TestDynamic.lean [number of random inputs] -/
namespace TestDynamic
open Certify Direct

def input (n : Nat) (rows : List (List Int)) (proj : Option (List Nat)) : Input :=
  let ids := Array.range (n+1)
  let prices := ids.map fun (j : Nat) =>
    let hi : Gauss := ⟨(j : Int)-3, (j%3 : Int)-1⟩
    let lo : Gauss := if j%5 == 0 then ⟨-hi.re,-hi.im⟩ else ⟨hi.im+1,hi.re-1⟩
    (hi,lo)
  let weights : Weighting := { num := prices, den := ids.map (fun v => 2+v%5)
                               scale := ⟨-2,1⟩, scaleDen := 7 }
  { vars := n, cnf := rows.map fun row => row.map fun x => ⟨x.natAbs,decide (x > 0)⟩
    proj, weights := some weights }

def val (m v : Nat) := m.testBit (v-1)

/-- Count full models, price each distinct projection once. -/
def oracle (i : Input) : Answer := Id.run do
  let visible := inProj i.shown
  let vs := ((List.range i.vars).map (·+1)).filter visible
  let mask := vs.foldl (fun p v => p+2^(v-1)) 0
  let mut seen : Std.HashMap Nat Unit := {}
  let mut full := 0
  let mut sum := Gauss.zero
  for m in [:2^i.vars] do
    if !i.cnf.eval (val m) then continue
    full := full+1
    let id := m &&& mask
    if seen.contains id then continue
    seen := seen.insert id ()
    let mut term := Gauss.one
    if let some w := i.weights then
      for v in vs do term := term * w.weights v (val m v)
    sum := sum + term
  match i.weights with
  | none => return ⟨full,seen.size,sum,1⟩
  | some w => return ⟨full,seen.size,w.scale*sum,w.total i.vars visible⟩

def check (ok : Bool) (label : String) : IO Unit := do
  unless ok do throw (IO.userError label)

def verify (i : Input) (c : Dynamic.Config) (label : String) : IO Dynamic.Stats := do
  let some (a,s) := Dynamic.runWith i 5000000 c | throw (IO.userError s!"decline {label}")
  let o := oracle i
  check (a.models == o.models && a.projections == o.projections &&
         a.denominator == o.denominator && a.numerator == o.numerator) s!"count {label}"
  check (s.completed == s.splits+1 && s.peakPending ≤ max 1 c.maxPending &&
         s.restarts ≤ c.maxRestarts && s.search.used ≤ 5000000) s!"stats {label}"
  return s

def fast : Dynamic.Config := { first := 1, options := Shared.raw }

def directed : IO Unit := do
  let rows := [[1,2],[2,3],[3,4],[4,5],[5,6],[6,7],[7,8],[8,9],[9,10]]
  let i := input 11 rows (some [1,2,3,4,5,6,7,9,11])
  for trigger in [Dynamic.Trigger.decisions,.components] do
    let c := { fast with trigger }
    let s ← verify i c "chain"
    IO.println s!"{repr trigger} {Dynamic.describe s}"
    check (s.restarts > 1 && s.rolledBack > 0 && s.carried > 0) "no restart with completed mass"
    check ((Dynamic.runWith i (s.search.used-1) c).isNone) "partial answer at fuel limit"
    check ((Dynamic.runWith i s.search.used c).isSome) "incorrect fuel accounting"
  let j := input 11 ([[-1,2],[-1,-2]] ++ rows) (some [1,2,3,4,5,6,7])
  let s ← verify j { fast with trigger := .conflicts, first := 0 } "conflict"
  IO.println s!"conflict {Dynamic.describe s}"
  check (s.warm > 0 && s.replays > 0 && s.search.learned > 0) "missing learning or replay"
  let s ← verify i { fast with maxRestarts := 1 } "restart limit"
  check (s.restarts == 1) "restart limit"
  let s ← verify i { fast with maxPending := 2 } "frontier limit"
  check (s.peakPending == 2) "pending limit"
  let s ← verify i { fast with maxSplits := 3 } "split limit"
  check (s.splits == 3 && s.completed == 4) "split limit dropped a pending cube"
  let s ← verify i { fast with maxRestarts := 0 } "disabled restarts"
  check (s.splits == 0 && s.restarts == 0) "disabled restarts"
  for p in [some [],some [1],some [1,3],none] do
    for rs in [[],[[]],[[1],[-1]],[[1,2],[3,4]],[[1,-1],[2,2,3]]] do
      let _ ← verify (input 5 rs p) fast "edge"
  let _ ← verify (input 0 [] none) fast "empty"
  pure ()

def randomInput (seed : Nat) : Input := Id.run do
  let n := 5+seed%5
  let mut r := seed
  let mut rows := []
  for j in [:n+seed%(4*n)] do
    let mut vars := Array.range n
    let mut row := []
    for k in [:if j%5 == 0 then 2 else 3] do
      r := (r*48271)%2147483647
      vars := vars.swapIfInBounds (k+r%(n-k)) k
      let v := (vars[k]! : Int)+1
      row := (if r.testBit 21 then v else -v) :: row
    rows := row :: rows
  let proj := if seed%3 == 0 then none else
    some (((List.range n).map (·+1)).filter (fun j => r.testBit (j+7)))
  let i := input n rows proj
  return if seed%4 == 0 then { i with weights := none } else i

def random (count : Nat) : IO Unit := do
  let mut restarts := 0
  let mut carried := 0
  let mut replays := 0
  let mut hits := 0
  for j in [:count] do
    let seed := 9053+j
    let i := randomInput seed
    let options := if j%7 == 0 then ({} : Shared.Options) else
      { Shared.raw with indexed := j%2 == 0, entries := j%8, deferJump := j%3 == 0,
                        schedule := { first := 1, cap := 4, reduceEvery := 2 } }
    let trigger := #[Dynamic.Trigger.conflicts,.decisions,.components][j%3]!
    let c : Dynamic.Config := { options, trigger, first := j/3%3, maxPending := 2+j%10 }
    let s ← verify i c s!"seed {seed}"
    restarts := restarts+s.restarts
    carried := carried+s.carried
    replays := replays+s.replays
    hits := hits+s.search.hits
  IO.println s!"{count} random inputs, {restarts} cube restarts, {carried} with models, {replays} replays, {hits} cache hits"

end TestDynamic

def main (args : List String) : IO Unit := do
  TestDynamic.directed
  TestDynamic.random (((args.head?).bind String.toNat?).getD 128)
