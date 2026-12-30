-- SPDX-License-Identifier: MIT
import Direct.Jump
import Direct.Search
import Direct.Input

/- Visible-first enumeration, following direct_count/project/project_enum.hpp.
The Lean answer also records the full number of extensions, so a first
witness alone cannot close a projected leaf. Count hidden residuals and
share their exact component cache across all visible assignments. -/
namespace Direct.Project
open Certify Search

structure Context where
  rows : Rows
  visible : List Nat
  hidden : List Nat
  weights : Option Weighting
  active : Nat
  scan : Nat

structure State where
  db : Jump.State
  cache : Lean.HashMap Rows Counts := {}
  stored : Nat := 0
  total : Counts := zero

/-- Only coordinates absent from the normalized CNF are factored out here.
Such a shown bit contributes both prices even if its sum is zero. -/
def context (i : Input) (rows : Rows) (db : Jump.State) : Option (Context × Counts) := do
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let mut visible := #[]
  let mut hidden := #[]
  let mut scalar := one
  let mut freeShown := 0
  let mut freeHidden := 0
  for v in [1:i.vars+1] do
    let shown := inProj cfg.shown v
    if db.activity[v]! == 0 then
      if !shown then freeHidden := freeHidden+1
      else if i.weights.isNone then freeShown := freeShown+1
      else scalar := product scalar (unconstrained cfg v)
    else if shown then
      visible := visible.push v
      guard (visible.size ≤ 128)
    else hidden := hidden.push v
  let a := 2^freeShown
  let factor := product scalar ⟨a*2^freeHidden,a,⟨a,0⟩⟩
  let active := hidden.size+visible.size
  return (⟨rows,visible.toList,hidden.toList,i.weights,active,volume rows+active⟩,factor)

/-- Projected decisions and all their implications are fixed. The remaining
unassigned hidden variables include any that lost their last occurrence. -/
def extensions (ctx : Context) (s : State) : Option (Nat × State) := do
  if s.db.trail.size == ctx.active then return (1,s)
  guard (s.db.left ≥ ctx.scan)
  let mut rows := #[]
  for c in ctx.rows do
    if c.any (fun x => s.db.values[x.natAbs]! == x) then continue
    let rest := c.filter (fun x => s.db.values[x.natAbs]! == 0)
    rows := rows.push rest
  let vars := ctx.hidden.filter (fun v => s.db.values[v]! == 0)
  let engine : Engine := ⟨s.db.left-ctx.scan,s.cache,s.stored⟩
  let (a,t) ← Search.visit ⟨none,none⟩ (min 1024 (2*vars.length+2)) rows.toList vars engine
  return (a.full,{ s with db := { s.db with left := t.fuel }, cache := t.cache, stored := t.stored })

def record (ctx : Context) (s : State) : Option State := do
  let (n,t) ← extensions ctx s
  if n == 0 then return t
  let cost := if ctx.weights.isSome then ctx.visible.length else 0
  guard (t.total.visible < 8192 && t.db.left ≥ cost)
  let mut price := Gauss.one
  if let some w := ctx.weights then
    for v in ctx.visible do
      price := price*w.weights v (decide (t.db.values[v]! > 0))
  let a := t.total
  return { t with db := { t.db with left := t.db.left-cost }, total := ⟨a.full+n,a.visible+1,a.mass+price⟩ }

/-- Forward propagation and both rollbacks reuse the same watched database.
No blocking clauses or price-dependent feasibility tests are needed. -/
def walk (ctx : Context) (remaining : List Nat) (s : State) : Option State := do
  guard (s.db.left > 0)
  let t := { s with db := { s.db with left := s.db.left-1 } }
  match remaining with
  | [] => record ctx t
  | v :: vs =>
    if t.db.values[v]! != 0 then return ← walk ctx vs t
    let mut next := t
    for x in [(v : Int),-(v : Int)] do
      let level := next.db.level
      let mark := next.db.trail.size
      let db ← Jump.propagate (Jump.enqueue { next.db with level := level+1 } x none)
      next := { next with db }
      if db.bad.isNone then next ← walk ctx vs next
      let undo := 1+next.db.trail.size-mark
      guard (undo ≤ next.db.left)
      next := { next with db := Jump.backtrack { next.db with left := next.db.left-undo } level }
    return next

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let setup := 1+inputWork i+2*i.vars
  guard (setup < fuel)
  let rows ← normalize i
  let db ← Jump.propagate (← Jump.setup i.vars rows (fuel-setup))
  if db.bad.isSome then return ⟨0,0,.zero,1⟩
  let (ctx,scalar) ← context i rows db
  let s ← walk ctx ctx.visible { db }
  let a := product scalar s.total
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj i.shown)⟩

end Direct.Project
