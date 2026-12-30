-- SPDX-License-Identifier: MIT
import Direct.Prefix
import Direct.Run

/- Functional dependence for projected counting. Two copies of the input
share every shown variable. A SAT witness removes candidates, while an
UNSAT result for the remaining disjunction licenses their promotion. -/
namespace Direct.Determined
open Lean Certify Search

structure Result where
  fixed : List Nat
  hidden : Nat
  queries : Nat
  conflicts : Nat
  left : Nat
deriving Inhabited

def twin (n : Nat) (shown : Option (Array Bool)) (x : Int) : Int :=
  if inProj shown x.natAbs then x else
    if x > 0 then x+n else x-n

/-- An indicator is allowed to be true only when the two copies differ.
Only this implication is needed since we demand at least one indicator. -/
def disagreement (n : Nat) (vs : List Nat) : Rows := Id.run do
  let mut rows := []
  let mut root := []
  for v in vs do
    let x := (v : Int)
    let y := x+n
    let d := y+n
    root := d :: root
    rows := [-d,x,y] :: [-d,-x,-y] :: rows
  return root :: rows

def analyze (i : Input) (fuel : Nat) (maxQueries := 64) : Option Result := do
  guard (i.proj.isSome && i.vars ≤ 32768 && i.cnf.length ≤ 100000)
  let setup := 1+4*i.vars+6*inputWork i
  guard (setup < fuel)
  let shown := i.shown
  let rs ← normalize i
  let mut active := Array.replicate (i.vars+1) false
  for c in rs do
    for x in c do active := active.set! x.natAbs true
  let mut vs := []
  let mut hidden := 0
  for v in [1:i.vars+1] do
    if !inProj shown v then
      hidden := hidden + 1
      if active[v]! then vs := v :: vs
  guard (!vs.isEmpty)
  let both := rs ++ rs.map (fun c => c.map (twin i.vars shown))
  let mut left := fuel-setup
  let mut conflicts := 0
  for j in [:maxQueries] do
    let cost := 1+12*vs.length
    guard (cost < left && !vs.isEmpty)
    let rows := disagreement i.vars vs ++ both
    let (t,unsat) ← Prefix.solve (← Trail.setup (3*i.vars) rows (left-cost))
    left := t.db.left
    conflicts := conflicts+t.conflicts
    if unsat then return ⟨vs,hidden,j+1,conflicts,left⟩
    let next := vs.filter fun v =>
      let a := t.db.values[v]!
      let b := t.db.values[v+i.vars]!
      a == 0 || b == 0 || (a > 0) == (b > 0)
    guard (next.length < vs.length)
    vs := next
  none

/-- Newly shown coordinates have unit prices and denomination one, even
if the input specified arbitrary prices on hidden literals. -/
def promote (i : Input) (fixed : List Nat) : Input := Id.run do
  let shown := i.shown
  let proj := some (fixed ++ i.proj.getD [])
  let some w := i.weights | return { i with proj }
  let mut num := w.num
  let mut den := w.den
  for v in fixed do
    if inProj shown v then continue
    if v < num.size then num := num.set! v (.one,.one)
    if v < den.size then den := den.set! v 1
  return { i with proj, weights := some { w with num,den } }

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let budget := min 25000000 (fuel/3)
  let a ← analyze i budget
  let j := promote i a.fixed
  let rest := fuel-budget+a.left
  let k := if i.weights.isNone && a.fixed.length == a.hidden then rest/3 else 0
  let detail := s!"hidden {a.hidden} promoted {a.fixed.length} queries {a.queries} conflicts {a.conflicts} satUsed {budget-a.left}"
  if k > 0 then
    if let some z := Join.run j k then return (z,detail ++ " via joins")
  let (z,_) ← Shared.run j (rest-k)
  return (z,detail ++ " via shared")

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Determined
