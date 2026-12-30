-- SPDX-License-Identifier: MIT
import Direct.Cache
open Direct

def main : IO Unit := do
  let a := Cache.pack [[-2,1],[9],[]]
  let b := Cache.pack [[9],[],[1,-2]]
  let x := Cache.pack [[2,1],[9],[]]
  let y := Cache.pack [[-2,1],[-9],[]]
  unless a == b && a != x && a != y do throw (IO.userError "canonical encoding failed")
  let x := { x with digest := a.digest }
  let s := Cache.insertKey { maxEntries := 2 } a Search.one 7
  let s := Cache.insertKey s x Search.zero 8
  let (hit,s) := Cache.lookupKey s b
  unless hit == some Search.one && (s.table.find? b).map (·.node) == some 7 do
    throw (IO.userError "hash collision or node mismatch")
  let s := Cache.insertKey s y Search.one
  unless s.evictions == 1 && s.table.contains a && !s.table.contains x do
    throw (IO.userError "LRU failed")
  let s := Cache.insertKey { maxBytes := 1 } a Search.one
  unless s.table.size == 0 do throw (IO.userError "byte cap")
  let mut c : Cache.State := { maxEntries := 17 }
  for i in [:5000] do
    let row := [[(i:Int)+1,-9]]
    c := Cache.insert c row Search.one
    let (answer,next) := Cache.lookup c row
    c := next
    unless answer == some Search.one && c.table.size ≤ 17 && c.bytes ≤ c.maxBytes do
      throw (IO.userError "churn")
  IO.println s!"cache passed, hits {c.hits}, evictions {c.evictions}"

