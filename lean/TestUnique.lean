-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

/-- Encode any relation on three inputs by excluding its missing points. -/
def relation (mask : Nat) : Search.Rows := Id.run do
  let mut rows := []
  for a in [:8] do
    if mask.testBit a then continue
    let row := (List.range 3).map fun j =>
      if a.testBit j then -(Int.ofNat (j+1)) else Int.ofNat (j+1)
    rows := row :: rows
  return rows

def main (args : List String) : IO Unit := do
  let start := arg args 0 0
  let count := arg args 1 16
  let mut cases := 0
  for seed in [start:start+count] do
    let rs := relation (seed%256)
    for mask in [:8] do
      let shown := ((List.range 3).filter (fun j => mask.testBit j)).map (·+1)
      for price in [0,3,7] do
        let i := { make 3 rs price with proj := some shown }
        check i (Compact.run i budget Search.run) s!"relation={seed} mask={mask} price={price}"
        cases := cases+1
  IO.println s!"Unique passed {cases} relation, projection and price combinations"
