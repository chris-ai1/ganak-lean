-- SPDX-License-Identifier: MIT
import Direct.Hyper
open Direct
def main : IO Unit := do
  for n in [2:202] do
    let nets := (Array.range (n-1)).map fun j => (⟨#[j,j+1],1,j+1⟩ : Hyper.Net)
    let some p := Hyper.partition n nets | throw (IO.userError "path partition")
    let actual := nets.foldl (fun cost h =>
      cost + (p.side[h.pins[0]!]! != p.side[h.pins[1]!]!).toNat) 0
    unless p.cost == actual && actual == 1 && p.left == n/2 do throw (IO.userError "bad cut")
  for dual in [false,true] do
    let rows := (List.range 127).map fun j => [(Int.ofNat j)+1,(Int.ofNat j)+2]
    let some h := Hyper.analyze 128 rows 100000 none { dual } | throw (IO.userError "hyper declined")
    unless h.ranks.size == 129 && h.ranks[0]! == 0 && h.cuts > 0 do throw (IO.userError "bad ranks")
    unless (Hyper.analyze 128 rows 100000 none { dual, pinBudget := 1 }).isNone do
      throw (IO.userError "pin budget exceeded")
  IO.println "200 independent cut checks and both hypergraph modes passed"

