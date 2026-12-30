-- SPDX-License-Identifier: MIT
import Direct.Shared
import Direct.Input
namespace Direct.Blocked
open Lean Certify Search
structure Deletion where
  row : List Int
  pivot : Int
deriving Inhabited, Repr
structure Plan where
  rows : Rows
  dropped : Array Deletion
  work : Nat
deriving Repr

/-- All input rows must be normalized. A hidden pivot leaves the
projection unchanged. Recover full multiplicity in reverse order. -/
def plan (rows : Rows) (shown : Option (Array Bool)) (fuel : Nat)
    (limit := 48) : Option Plan := do
  let mut work := volume rows
  guard (work ≤ fuel)
  let mut occ : HashMap Int (List Nat) := {}
  let rs := rows.foldl Array.push #[]
  let widths := rs.map List.length
  for j in [:rs.size] do
    for x in rs[j]! do
      occ := occ.insert x (j :: occ.getD x [])
  let mut live := Array.replicate rs.size true
  let mut dropped := #[]
  for _ in [:min rs.size limit] do
    let before := dropped.size
    for j in [:rs.size] do
      if dropped.size ≥ limit || work ≥ fuel then break
      work := work+1
      if !live[j]! || widths[j]! > 64 then continue
      let row := rs[j]!
      for x in row do
        if work ≥ fuel then break
        if inProj shown x.natAbs then continue
        let mut blocked := true
        for other in occ.getD (-x) [] do
          if work ≥ fuel then
            blocked := false
            break
          work := work+1
          if !live[other]! then continue
          let d := rs[other]!
          let charge := (1+widths[j]!)*(1+widths[other]!)
          if work+charge > fuel then
            blocked := false
            work := fuel
            break
          work := work+charge
          if !row.any (fun y => y != x && d.contains (-y)) then
            blocked := false
            break
        if blocked then
          dropped := dropped.push ⟨row,x⟩
          live := live.set! j false
          break
    if before == dropped.size || dropped.size ≥ limit || work ≥ fuel then break
  let mut kept := #[]
  for j in [:rs.size] do
    if live[j]! then kept := kept.push rs[j]!
  return ⟨kept.toList,dropped,work⟩

structure Stats where
  deletions : Nat
  corrections : Nat
  excess : Nat
  work : Nat
deriving Repr

def run (i : Input) (fuel : Nat) (limit := 48) : Option (Answer × Stats) := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let cost := inputWork i
  guard (cost < fuel)
  let rows ← normalize i
  let p ← plan rows i.shown (min 2000000 ((fuel-cost)/8)) limit
  let (a,t) ← Shared.count i p.rows (fuel-cost-p.work) #[] {} {} true true
  let mut left := fuel-cost-p.work-t.used
  let mut full := a.models
  let mut current := p.rows
  let mut calls := 0
  let raw := { i with proj := none, weights := none }
  for del in p.dropped.reverse do
    if full == 0 then break
    let assumptions := del.row.map fun x => [-x]
    let (extra,s) ← Shared.count raw (assumptions ++ current) left #[] {} {} true true
    guard (extra.models ≤ full)
    full := full-extra.models
    current := del.row :: current
    left := left-s.used
    calls := calls+1
  guard (full ≥ a.projections && (full == 0) == (a.projections == 0))
  return ({ a with models := full },⟨p.dropped.size,calls,a.models-full,fuel-left⟩)
end Direct.Blocked
