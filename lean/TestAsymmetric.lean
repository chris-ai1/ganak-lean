-- SPDX-License-Identifier: MIT
import Direct.Precheck

open Direct Direct.Precheck Direct.Search

def sweep (rows : Rows) (fuel : Nat) := Advanced.asymmetric { rows } fuel

def directed (rows want : Rows) : IO Unit := do
  let result := sweep rows budget
  unless result.rows == want do
    throw <| IO.userError s!"unexpected result {rows} → {result.rows}, expected {want}"
  for fuel in [:result.used+2] do
    let r := sweep rows fuel
    unless r.used ≤ fuel do throw <| IO.userError "over budget"
    verify 5 rows r.rows s!"directed {fuel}"
    if fuel ≥ result.used && r.rows != want then throw <| IO.userError "exact budget"

def main (args : List String) : IO Unit := do
  -- The candidate is the only clause and must not propagate itself.
  directed [[1,2,3]] [[1,2,3]]
  -- Duplicate clauses must not both disappear.
  directed [[1,2,3],[3,2,1]] [[3,2,1]]
  -- Under -1 and -2, the other clauses force 4 and therefore 3.
  directed [[1,2,3],[1,2,4],[-4,3]] [[1,2,4],[-4,3]]
  -- A false literal is redundant, but the original clause is necessary.
  directed [[1,2,3],[1,-2]] [[1,3],[1,-2]]
  -- A replacement unit is available to later candidates in this sweep.
  directed [[1,2,3],[1,-2],[1,-3],[4,5,1]] [[1],[1,-2],[1,-3]]
  directed [[1,2,3],[-1],[-2],[-3]] [[]]
  directed [[1,2,3],[-1,-2,-3]] [[1,2,3],[-1,-2,-3]]
  directed [[1,2,3],[1,2,4],[1,2,-4]] [[1,2]]
  let wide := (List.range 128).map (fun v => Int.ofNat (v+1))
  let units := (wide.drop 1).map (fun x => [-x])
  unless (sweep (wide :: units) budget).rows == [1] :: units do
    throw <| IO.userError "wide candidate"
  -- All sign patterns over three variables, mixed with four binary
  -- implications. Check every subformula against all eight assignments.
  let triples := (List.range 8).map (fun bits =>
    [1,2,3].map (fun v => if bits.testBit (v-1) then (v : Int) else -(v : Int)))
  let pool : Rows := triples ++ [[-1,2],[-2,3],[-3,1],[1,2]]
  for mask in [:4096] do
    let rows := pool.zipIdx.filterMap (fun (c,i) => if mask.testBit i then some c else none)
    let r := sweep rows budget
    verify 3 rows r.rows s!"subset {mask}"
  let count := arg args 0 128
  let mut changed := 0
  for seed in [1:count+1] do
    let n := 4 + seed%4
    let rs := randomRows n seed
    let rows := if seed%3 == 0 then rs ++ rs else rs
    let r := sweep rows budget
    if r.rows != rows then changed := changed+1
    for limit in [3*volume rows+1, r.used/2, r.used-1, r.used] do
      let p := sweep rows limit
      unless p.used ≤ limit do throw <| IO.userError s!"over budget {seed}"
      verify n rows p.rows s!"seed {seed} budget {limit}"
    let i := make n rows seed
    let j := { i with cnf := (make n r.rows seed).cnf }
    unless same (oracle i) (oracle j) do throw <| IO.userError s!"prices {seed}"
  IO.println s!"Asymmetric passed directed budgets, width 128, 4096 subsets, {count} mixed cases ({changed} changed)"
