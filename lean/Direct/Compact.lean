-- SPDX-License-Identifier: MIT
import Direct.Reduce
import Direct.Unique
import Direct.Input
import Direct.Preprocess

namespace Direct.Compact
open Lean Certify Search

structure System where
  roots : Array Int
  fixed : Search.Trail
  rows : Rows
  left : Nat

def rewrite (rows : Rows) (rep : HashMap Int Int) : Rows := Id.run do
  let mut out := #[]
  for c in rows do
    let mut seen : HashMap Int Unit := {}
    let mut row := #[]
    let mut taut := false
    for x in c do
      let y := rep.getD x x
      if seen.contains (-y) then
        taut := true
        break
      if !seen.contains y then
        row := row.push y
        seen := seen.insert y ()
    if !taut then out := out.push row.toList
  return out.toList

def contract (n : Nat) (rows : Rows) (fuel : Nat) : Option System := do
  let mut s : System := ⟨(Array.range (n+1)).map Int.ofNat,{},rows,fuel⟩
  for round in [:33] do
    let (answer,left) ← Reduce.closure s.rows s.left
    let some (rs,t) := answer | return { s with rows := [[]], left }
    let mut fixed := s.fixed
    for (v,b) in t.toList do fixed := fixed.insert v b
    s := { s with rows := rs, fixed, left }
    let price := 12 * volume rs + n
    if round == 32 || rs.isEmpty || price > s.left/2 then break
    s := { s with left := s.left-price }
    let some rep := Preprocess.aliases rs | return { s with rows := [[]] }
    if rep.isEmpty then break
    s := { s with rows := rewrite rs rep, roots := s.roots.map (fun x => rep.getD x x) }
  let dedupCost := 8 * volume s.rows
  if dedupCost > s.left/2 || s.rows.length < 2 then return s
  return { s with rows := Reduce.deduplicate s.rows, left := s.left-dedupCost }

abbrev Column := Direct.Unique.Column

def columns (i : Input) (roots : Array Int) : Array Column := Id.run do
  let shown := i.shown
  let mut cs := Array.replicate (i.vars+1) ({} : Column)
  for v in [1:i.vars+1] do
    if !inProj shown v then continue
    let x := roots[v]!
    let a := cs[x.natAbs]!
    if let some w := i.weights then
      cs := cs.set! x.natAbs ⟨true,a.hi*w.weights v (x>0),a.lo*w.weights v (x<0)⟩
    else cs := cs.set! x.natAbs { a with visible := true }
  return cs

def unique (v : Nat) (cs : Array Column) (rows : Array (List Int))
    (ids : List Nat) : Bool := Id.run do
  let some t := Unique.tables v cs rows ids | return false
  return t.off ^^^ t.on == t.mask && (!cs[v]!.visible || t.visible == t.cols.length)

structure Trimmed where
  rows : Rows
  defined : HashMap Nat Unit
  left : Nat

def trim (s : System) (cs : Array Column) : Trimmed := Id.run do
  let rows := (s.rows.foldl Array.push #[])
  let widths := rows.map List.length
  let inc := incidence s.rows
  let mut live := Array.replicate rows.size true
  let mut defined : HashMap Nat Unit := {}
  let mut left := s.left
  let mut todo := inc.toList.map (·.1)
  for _ in [:volume s.rows * 2] do
    let v :: rest := todo | break
    todo := rest
    if defined.contains v || cs[v]!.hi != cs[v]!.lo then continue
    let ids := inc.getD v []
    if ids.length+1 > left/2 then break
    left := left-(ids.length+1)
    let js := ids.filter fun j => live[j]!
    if js.isEmpty || js.length > 64 || js.any (fun j => widths[j]! > 11) then continue
    if js.length == 1 && widths[js.head!]! > 1 then continue
    let cost := 176*js.length
    if cost > left/2 then continue
    left := left-cost
    if !unique v cs rows js then continue
    defined := defined.insert v ()
    for j in js do
      live := live.set! j false
      for x in rows[j]! do
        if x.natAbs != v then todo := x.natAbs :: todo
  let mut keep := #[]
  for j in [:rows.size] do
    if live[j]! then keep := keep.push rows[j]!
  return ⟨keep.toList,defined,left⟩

structure Plan where
  input : Input
  fullFactor : Nat
  visibleFactor : Nat
  multiplier : Gauss
  denominator : Nat
  left : Nat
  aliases : Nat
  fixed : Nat
  definitions : Nat

def pack (i : Input) (s : System) (cs : Array Column) (t : Trimmed) : Plan := Id.run do
  let mut dense := Array.replicate (i.vars+1) 0
  let mut num : Array (Gauss × Gauss) := #[(.one,.one)]
  let mut visible := #[]
  let mut weighted := false
  let mut fullFree := 0
  let mut shownFree := 0
  let mut unpriced := 0
  let mut aliases := 0
  let mut mult := (i.weights.map (·.scale)).getD Gauss.one
  let shown := i.shown
  let den := (i.weights.map (fun w => w.total i.vars (inProj shown))).getD 1
  let occ := incidence t.rows
  for v in [1:i.vars+1] do
    if s.roots[v]! != (v : Int) then
      aliases := aliases+1
      continue
    let a := cs[v]!
    if let some b := s.fixed.get? v then
      mult := mult * (if b then a.hi else a.lo)
    else if t.defined.contains v then mult := mult*a.hi
    else if !occ.contains v then
      fullFree := fullFree+1
      if a.visible then
        shownFree := shownFree+1
        if a.hi == Gauss.one && a.lo == Gauss.one then unpriced := unpriced+1
        else mult := mult*(a.hi+a.lo)
    else
      dense := dense.set! v num.size
      if a.visible then visible := visible.push num.size
      if a.hi != Gauss.one || a.lo != Gauss.one then weighted := true
      num := num.push (a.hi,a.lo)
  if unpriced > 0 then mult := mult * ⟨2^unpriced,0⟩
  let n := num.size-1
  let cnf := t.rows.map fun r => r.map fun x => (⟨dense[x.natAbs]!,decide (x>0)⟩ : Lit)
  let proj := if visible.size == n then none else some visible.toList
  let weights := if weighted then some ({num, den := Array.replicate num.size 1} : Weighting) else none
  let input : Input := { vars := n, cnf, proj, weights }
  return ⟨input,2^fullFree,2^shownFree,mult,den,t.left,aliases,s.fixed.size,t.defined.size⟩

def prepareWith (i : Input) (fuel : Nat) (bounded : Bool) : Option Plan := do
  guard (i.vars ≤ 500000 && i.vars < fuel)
  let raw := inputWork i
  guard (raw < fuel)
  let rows ← normalize i
  let cost := raw + 8*i.vars + 6*volume rows
  guard (cost < fuel)
  let s ← contract i.vars rows (fuel-cost)
  let cs := columns i s.roots
  let t := trim s cs
  if !bounded || t.rows.isEmpty || t.rows == [[]] then return pack i s cs t
  let r := Unique.run { rows := t.rows, cols := cs, defined := t.defined, left := t.left }
  let p := pack i s r.cols ⟨r.rows,r.defined,r.left⟩
  return { p with aliases := p.aliases+r.aliases, fixed := p.fixed+r.fixed, definitions := t.defined.size+r.unique }

def prepare (i : Input) (fuel : Nat) : Option Plan :=
  prepareWith i fuel true

def run (i : Input) (fuel : Nat) (solve : Input → Nat → Option Answer) : Option Answer := do
  let p ← prepare i fuel
  let a ← solve p.input p.left
  return ⟨a.models*p.fullFactor,a.projections*p.visibleFactor,
    a.numerator*p.multiplier,a.denominator*p.denominator⟩

end Direct.Compact
