-- SPDX-License-Identifier: MIT
import Direct.Elimination

/- Assignment frontier over grouped clauses, adapted from
direct_count/frontier/grouped_sweep.hpp. A group forbids one bit pattern
per normalized clause. A live coordinate records a variable assignment,
and its cell counts compatible assignments to forgotten coordinates. -/
namespace Direct.Sweep
open Lean Certify Search

private structure Group where
  vars : Array Nat
  bad : List Nat
  hidden : Bool
deriving Inhabited

private structure Step where
  id : Nat
  merged : Array Nat
  close : Array Nat
deriving Inhabited

/-- Try cyclic tie orders. Prioritize scopes containing hidden variables.
Retain shown bits until every hidden coordinate is summed out, even when
their final occurrence is earlier. This prevents double counting images. -/
private def plan (cfg : Config) (fs : Array Group) (degree : Array Nat)
    (fuel : Nat) : Option (Array Step × Nat) := do
  let mut best := #[]
  let mut bound := 8000001
  let mut left := fuel
  let charge := fs.size * (fs.foldl (fun s g => s+g.vars.size+1) 0)
  let badCount := fs.foldl (fun s g => s+g.bad.length) 0
  let trials := min 8 fs.size
  for start in [:trials] do
    if charge > left then break
    left := left-charge
    let mut rem := degree
    let mut active := Array.replicate degree.size false
    let mut live := #[]
    let mut hidden := (fs.filter (·.hidden)).size
    let mut todo := (Array.range fs.size).map (fun j => (j+start*fs.size/trials)%fs.size)
    let mut trial := #[]
    let mut work := 0
    for _ in [:fs.size] do
      let mut pick := 0
      let mut score := 100000
      for j in [:todo.size] do
        let g := fs[todo[j]!]!
        if hidden > 0 && !g.hidden then continue
        let mut size := live.size
        let mut closes := 0
        for v in g.vars do
          if !active[v]! then size := size+1
          if rem[v]! == 1 && (hidden ≤ 1 || !inProj cfg.shown v) then closes := closes+1
        let cost := 64*(size-closes)+size
        if cost < score then
          pick := j
          score := cost
      let id := todo[pick]!
      todo := todo.eraseIdxIfInBounds pick
      let group := fs[id]!
      if group.hidden then hidden := hidden-1
      let mut merged := live
      for v in group.vars do
        rem := rem.modify v (·-1)
        if !active[v]! then
          merged := merged.push v
          active := active.set! v true
      if merged.size > 18 then break
      work := work+2^merged.size
      if work ≥ bound then break
      let mut close := #[]
      live := #[]
      for v in merged do
        if rem[v]! == 0 && (!inProj cfg.shown v || hidden == 0) then
          close := close.push v
          active := active.set! v false
        else live := live.push v
      trial := trial.push ⟨id,merged,close⟩
    if trial.size == fs.size then
      best := trial
      bound := work
    -- Keep enough fuel to run the best plan before trying another tie
    -- order. For merged width k, k² ≤ 2·2^k.
    if 18*bound+badCount+charge > left && !best.isEmpty then break
  guard (best.size == fs.size)
  return (best,left)

/-- Extend the assignment index map by doubling once per merged bit. -/
private def projection (merged scope : Array Nat) : Array Nat := Id.run do
  let mut a := #[0]
  for v in merged do
    let bit := match scope.finIdxOf? v with
      | none => 0
      | some j => 2^j.val
    for k in [:a.size] do a := a.push (a[k]!+bit)
  return a

private def execute (cfg : Config) (fs : Array Group) (steps : Array Step)
    (fuel : Nat) : Option Counts := do
  let mut left := fuel
  let mut cells := #[one]
  for step in steps do
    let g := fs[step.id]!
    let size := 2^step.merged.size
    let charge := 16*size+g.bad.length+step.merged.size^2
    guard (charge ≤ left)
    left := left-charge
    let mut allow := Array.replicate (2^g.vars.size) true
    for m in g.bad do allow := allow.set! m false
    let idx := projection step.merged g.vars
    -- Old live bits are the low bits. Newly introduced coordinates
    -- duplicate the old table before applying the grouped constraint.
    let mut table := #[]
    for m in [:size] do
      table := table.push (if allow[idx[m]!]! then cells[m%cells.size]! else zero)
    let mut vars := step.merged
    for shown in [false,true] do
      for v in step.close do
        if inProj cfg.shown v != shown then continue
        let j ← vars.finIdxOf? v
        let bit := 2^j.val
        let lo := literal cfg v false
        let hi := literal cfg v true
        let mut out := #[]
        for m in [:table.size] do
          if m &&& bit == 0 then
            out := out.push (branches shown (product lo table[m]!) (product hi table[m+bit]!))
        vars := vars.eraseIdx j.val
        table := out
    cells := table
  guard (cells.size == 1)
  return cells[0]!

def run (i : Input) (fuel : Nat) : Option Answer := do
  let work := i.vars+inputWork i
  guard (i.vars ≤ 200000 && work < fuel && i.cnf.length ≤ 500000)
  let rows ← normalize i
  if rows.any List.isEmpty then return ⟨0,0,.zero,1⟩
  guard (rows.all fun c => c.length ≤ 18)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let grouped := Tables.groupRows (Array.range (i.vars+1)) rows
  guard (grouped.size ≤ 768)
  let mut fs := #[]
  let mut degree := Array.replicate (i.vars+1) 0
  for (scope,bad) in grouped.toList do
    for v in scope do degree := degree.modify v (·+1)
    fs := fs.push (⟨scope.toArray,bad,scope.any (fun v => !inProj cfg.shown v)⟩ : Group)
  let (steps,left) ← plan cfg fs degree (fuel-work)
  let ans ← execute cfg fs steps left
  let free := ((List.range i.vars).map (·+1)).filter (fun v => degree[v]! == 0)
  let a := product ans (outside cfg free {} {})
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
end Direct.Sweep
