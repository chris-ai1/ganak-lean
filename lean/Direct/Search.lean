-- SPDX-License-Identifier: MIT
import Direct.Transversal
import Lean.Data.HashMap

namespace Direct.Search
open Lean Certify
abbrev Rows := List (List Int)
abbrev Incidence := HashMap Nat (List Nat)
abbrev Trail := HashMap Nat Bool
structure Config where
  shown : Option (Array Bool)
  weights : Option Weighting

structure Counts where
  full : Nat
  visible : Nat
  mass : Gauss
deriving Repr, BEq

def one : Counts := ⟨1,1,.one⟩
def zero : Counts := ⟨0,0,.zero⟩
instance : Inhabited Counts := ⟨zero⟩

def product (a b : Counts) : Counts :=
  ⟨a.full*b.full,a.visible*b.visible,a.mass*b.mass⟩

def literal (cfg : Config) (v : Nat) (b : Bool) : Counts :=
  match cfg.weights with
  | none => one
  | some w => if inProj cfg.shown v then ⟨1,1,w.weights v b⟩ else one

def unconstrained (cfg : Config) (v : Nat) : Counts :=
  if !inProj cfg.shown v then ⟨2,1,.one⟩
  else match cfg.weights with
    | none => ⟨2,2,⟨2,0⟩⟩
    | some w => ⟨2,2,w.weights v true + w.weights v false⟩

def branches (shown : Bool) (a b : Counts) : Counts :=
  let n := a.full+b.full
  if shown then ⟨n,a.visible+b.visible,a.mass+b.mass⟩
  else if n == 0 then zero else ⟨n,1,.one⟩

structure Engine where
  fuel : Nat
  cache : HashMap Rows Counts := {}
  stored : Nat := 0

def normalize (i : Input) : Option Rows := do
  let mut out := #[]
  -- Collapse repeated binary clauses before building implication lists.
  -- Keep the first occurrence and its literal order for deterministic ties.
  let dedup := i.cnf.length ≥ 4096
  let mut pairs : HashMap (Int × Int) Unit := {}
  for c in i.cnf do
    let mut signs : HashMap Nat Bool := {}
    let mut taut := false
    let mut row := #[]
    for l in c do
      guard (0 < l.var && l.var ≤ i.vars)
      if let some prev := signs.find? l.var then
        if prev != l.pos then taut := true
      else
        signs := signs.insert l.var l.pos
        row := row.push (if l.pos then (l.var : Int) else -(l.var : Int))
    if !taut then
      if dedup && row.size == 2 then
        let a := row[0]!
        let b := row[1]!
        let pair := if a < b then (a,b) else (b,a)
        if pairs.contains pair then continue
        pairs := pairs.insert pair ()
      out := out.push row.toList
  return out.toList

def volume (rows : Rows) : Nat := rows.foldl (fun n c => n+c.length+1) 1

def restrictRows (rows : Rows) (t : Trail) : Rows := Id.run do
  let mut out := #[]
  for row in rows do
    let mut keep := #[]
    let mut sat := false
    for x in row do
      if let some bit := t.find? x.natAbs then
        if bit == decide (x > 0) then
          sat := true
          break
      else keep := keep.push x
    if !sat then out := out.push keep.toList
  return out.toList

def propagate (rows : Rows) (vs : List Nat) (e : Engine) :
    Option (Option (Rows × Trail) × Engine) := do
  let mut t : Trail := {}
  let mut rs := rows
  let mut st := e
  for _ in [:vs.length+2] do
    let cost := volume rs
    guard (cost ≤ st.fuel)
    st := { st with fuel := st.fuel-cost }
    let mut change := false
    for row in rs do
      if row.isEmpty then return (none,st)
      if let [x] := row then
        if let some b := t.find? x.natAbs then
          if b != decide (x>0) then return (none,st)
        else
          change := true
          t := t.insert x.natAbs (decide (x>0))
    if !change then return (some (rs,t),st)
    rs := restrictRows rs t
  none

def incidence (rs : Rows) : Incidence := Id.run do
  let mut inc : Incidence := {}
  let mut id := 0
  for row in rs do
    for x in row do inc := inc.insert x.natAbs (id :: inc.findD x.natAbs [])
    id := id+1
  return inc

def outside (cfg : Config) (vs : List Nat) (t : Trail) (inc : Incidence) : Counts := Id.run do
  let mut ans := one
  let mut freeShown := 0
  let mut freeHidden := 0
  for v in vs do
    if inc.contains v then continue
    if let some b := t.find? v then
      if cfg.weights.isSome then ans := product ans (literal cfg v b)
    else if cfg.weights.isSome then ans := product ans (unconstrained cfg v)
    else if inProj cfg.shown v then freeShown := freeShown+1
    else freeHidden := freeHidden+1
  let k := 2 ^ freeShown
  return product ans ⟨k * 2^freeHidden,k,⟨k,0⟩⟩

structure Part where
  rows : Rows
  vars : List Nat
  pivot : Nat
deriving Inhabited

def components (cfg : Config) (rs : Array (List Int)) (inc : Incidence) : Array Part := Id.run do
  let mut out := #[]
  let mut seen := mkArray rs.size false
  let mut visited : HashMap Nat Unit := {}
  for i in [:rs.size] do
    if seen[i]! then continue
    let mut queue := #[i]
    seen := seen.set! i true
    let mut vs := #[]
    let mut best := 0
    let mut score := 0
    for j in [:rs.size] do
      if j ≥ queue.size then break
      for x in rs[queue[j]!]! do
        let v := x.natAbs
        if visited.contains v then continue
        visited := visited.insert v ()
        vs := vs.push v
        let ids := inc.findD v []
        let s := ids.length + (if inProj cfg.shown v then rs.size+1 else 0)
        if best == 0 || s > score then
          best := v
          score := s
        for id in ids do
          if !seen[id]! then
            queue := queue.push id
            seen := seen.set! id true
    let ids := queue.qsort (· < ·)
    out := out.push (⟨(ids.map (fun k => rs[k]!)).toList,vs.toList,best⟩ : Part)
  return out

def visit (cfg : Config) (depth : Nat) (rows : Rows) (vs : List Nat)
    (e : Engine) : Option (Counts × Engine) := do
  match depth with
  | 0 => none
  | d+1 =>
    let (a,t) ← propagate rows vs e
    let some (rs,units) := a | return (zero,t)
    let inc := incidence rs
    let scalar := outside cfg vs units inc
    if rs.isEmpty then return (scalar,t)
    if let some z := t.cache.find? rs then return (product scalar z,t)
    let parts := components cfg (rs.foldl Array.push #[]) inc
    let mut st := t
    let mut z := one
    if parts.size > 1 then
      for p in parts do
        let (v,q) ← visit cfg d p.rows p.vars st
        z := product z v
        st := q
        if z.full == 0 then break
    else
      let p := parts[0]!
      let (a,q) ← visit cfg d ([((p.pivot : Nat) : Int)] :: rs) p.vars st
      let (b,r) ← visit cfg d ([-(p.pivot : Int)] :: rs) p.vars q
      st := r
      z := branches (inProj cfg.shown p.pivot) a b
    let cost := volume rs
    if st.stored+cost ≤ 2000000 then
      st := { st with stored := st.stored+cost, cache := st.cache.insert rs z }
    return (product scalar z,st)

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let rows ← normalize i
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let (a,_) ← visit cfg (min 1024 (2*i.vars+2)) rows ((List.range i.vars).map (·+1)) { fuel }
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
end Direct.Search
