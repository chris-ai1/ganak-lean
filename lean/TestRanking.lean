-- SPDX-License-Identifier: MIT
import Direct.Run
open Direct Certify
def main : IO Unit := do
  let mut state := 123
  let mut cases := 0
  for j in [:60] do
    let n := 4+j%4
    let mut rows : Search.Rows := []
    for _ in [:2*n] do
      let mut row := []
      for _ in [:3] do
        state := (1664525*state+1013904223)%4294967296
        let v := 1+(state/1024)%n
        row := (if state.testBit 22 then (v:Int) else -(v:Int)) :: row
      rows := row :: rows
    let vs := (List.range n).filter fun v => state.testBit (v+12)
    let i : Input := ⟨n,rows.map (fun r => r.map fun x => ⟨x.natAbs,decide (x > 0)⟩),some (vs.map (·+1)),none⟩
    let mut models := 0
    let mut projections : Lean.HashMap Nat Unit := {}
    let mask := vs.foldl (fun acc v => acc ||| (1 <<< v)) 0
    for m in [:2^n] do
      if rows.all (fun r => r.any fun x => m.testBit (x.natAbs-1) == decide (x > 0)) then
        models := models+1
        projections := projections.insert (m &&& mask) ()
    for name in ["score","live","td","adaptive","frontier","hyper","primal"] do
      let some opts := Shared.optionsFor name | throw (IO.userError name)
      let some (a,_) := Shared.run i 10000000 opts | throw (IO.userError s!"declined {name}")
      unless a.models == models && a.projections == projections.size do
        throw (IO.userError s!"wrong count {j} {name}")
      cases := cases+1
  IO.println s!"{cases} ranking comparisons passed"

