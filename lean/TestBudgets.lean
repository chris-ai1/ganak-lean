-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def main (args : List String) : IO Unit := do
  let count := arg args 0 16
  let start := arg args 1 1
  let mut accepted := 0
  let mut declined := 0
  for seed in [start:start+count] do
    let rs := gate 5 1 2 ++ [[5,3],[3,4],[6,7]]
    let i := { make 8 rs seed with proj := some [1,2,4,6,6,8] }
    for k in [0,1,16,128,512,1024,2048,4096,8192,16384,100000,budget] do
      for a in [Inline.run i k Search.run,Cut.run i k Search.run,
          Compact.run i k Search.run,Remainder.run i k Search.run Search.run] do
        if a.isSome then
          check i a s!"budget {k} seed {seed}"
          accepted := accepted+1
        else declined := declined+1
  let i := { make 1 [[1]] 1 with proj := some (List.replicate 5000 1) }
  unless (Compact.prepare i 512).isNone && (Inline.measure i 512).isNone do
    throw <| IO.userError "raw size guard"
  IO.println s!"Budgets passed accepted={accepted} declined={declined}"
