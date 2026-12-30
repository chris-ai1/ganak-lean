-- SPDX-License-Identifier: MIT
import Direct.Precheck
open Certify Direct Direct.Precheck

def small (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 2)
  Search.run i fuel

def main (args : List String) : IO Unit := do
  let count := arg args 0 64
  let start := arg args 1 1
  for seed in [start:start+count] do
    let rows := ([[1,2],[3,4],[4,5],[5,3],[-5,6],[3,6]] : Search.Rows)
    let i := make 7 rows seed
    check i (Remainder.run i budget small Search.run) s!"partial {seed}"
    check i (Remainder.run i budget Search.run Search.run) s!"all {seed}"
    let n := 2+seed%6
    let random := make (n+1) (randomRows n seed) seed
    check random (Remainder.run random budget small Search.run) s!"free {seed}"
    check i (Compact.run i budget (fun q k =>
      Remainder.run q (k/2) small Search.run <|> Search.run q (k/2))) s!"combined {seed}"
  IO.println s!"Remainder passed {4*count} component and combined checks"
