-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let start := arg args 1 1
  for seed in [start:start+count] do
    let a := if seed.testBit 0 then (1 : Int) else -1
    let b := if seed.testBit 1 then (2 : Int) else -2
    let t := if seed.testBit 2 then (5 : Int) else -5
    let u := if seed.testBit 3 then (6 : Int) else -6
    let rows := gate t a b ++ gate u 3 (-4) ++ [[t,u,7],[1,3],[-1,4]]
    let src := make 7 rows seed
    let shown := (src.proj.getD [1,2,3,4,7]).filter (fun x => x != 5 && x != 6)
    let i := {src with proj := some shown}
    let some p := Inline.prepare i budget | throw <| IO.userError s!"no gate {seed}"
    unless p.removed == 2 && p.input.vars == 5 do throw <| IO.userError "gate count"
    check i (Inline.run i budget Search.run) s!"inline {seed}"
    if let some a := Inline.run src budget Search.run then
      check src (some a) s!"shown gate {seed}"
  IO.println s!"Inline passed {count} signed gate pairs"
