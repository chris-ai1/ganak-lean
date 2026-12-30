-- SPDX-License-Identifier: MIT
import Direct.Query

/- Parallel assumption SAT, following src/bdnnf/bdnnf_query.cpp batch_sat.
One bit per cube, one bottom-up traversal for every 64 queries. -/
namespace Direct.Query
open Certify

private def scanChunk (g : BDNNF.Circuit) (shown : Option (Array Bool))
    (qs : Array (List Int)) (zero : Array UInt64) :
    Option (Array String × Array UInt64) := do
  let mut kill := zero
  let mut changed := #[]
  let mut all := (0 : UInt64)
  for j in [:qs.size] do
    let mask := (1 : UInt64) <<< j.toUInt64
    all := all ||| mask
    for x in qs[j]! do
      guard (0 < x.natAbs && x.natAbs ≤ g.vars && inProj shown x.natAbs)
      let k := slot (-x)
      if kill[k]! == 0 then changed := changed.push k
      kill := kill.modify k (· ||| mask)
      -- Contradictions also kill queries about free variables.
      if kill[slot x]! &&& mask != 0 then all := all ^^^ (all &&& mask)
  let mut values := #[0,all]
  for nd in g.nodes do
    let mut z := all
    match nd with
    | .conj kids units _ =>
      for k in kids do z := z &&& values[k]!
      for x in units do z := z &&& (~~~kill[slot x]!)
    | .choice arcs =>
      z := 0
      for (ls,k) in arcs do
        let mut live := values[k]!
        for x in ls do live := live &&& (~~~kill[slot x]!)
        z := z ||| live
    values := values.push z
  let bits := values[g.root]!
  let out := (Array.range qs.size).map fun j =>
    if (bits >>> j.toUInt64) &&& 1 == 1 then "sat" else "unsat"
  for k in changed do kill := kill.set! k 0
  return (out,kill)

def satChunk (g : BDNNF.Circuit) (shown : Option (Array Bool))
    (qs : Array (List Int)) : Option (Array String) := do
  guard (qs.size ≤ 64)
  return (← scanChunk g shown qs (Array.replicate (2*g.vars+2) 0)).1

def satMany (i : Input) (g : BDNNF.Circuit) (args : List String) : Option String := do
  let shown := i.shown
  -- Each chunk has at most 64 lanes. Reuse the dense mask table
  -- and clear only slots written by the preceding chunk.
  let mut kill := Array.replicate (2*g.vars+2) (0 : UInt64)
  let mut qs := #[]
  let mut out := #[]
  let mut current := []
  for token in args ++ ["|"] do
    if token == "|" then
      qs := qs.push current
      current := []
      if qs.size == 64 then
        let (labels,next) ← scanChunk g shown qs kill
        kill := next
        out := out ++ labels
        qs := #[]
    else
      let x ← token.toInt?
      current := x :: current
  if !qs.isEmpty then out := out ++ (← scanChunk g shown qs kill).1
  return String.intercalate " " out.toList
end Direct.Query

