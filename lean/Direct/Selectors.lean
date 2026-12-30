-- SPDX-License-Identifier: MIT
import Direct.SelectorLayout

namespace Direct.Selectors
open Lean Certify Search SelectorLayout Obligations

/-- All enabled selectors may be set independently except for the
all-off assignment. A hidden enabled selector witnesses the visible
all-off projection too. Private variables are visible by construction. -/
def choices (cfg : Config) (row : Array Site) (disabled : Nat) : Counts := Id.run do
  let mut visible := one
  let mut off := Gauss.one
  let mut enabled := 0
  let mut hidden := false
  for s in row do
    let v := s.lit.natAbs
    let available := !disabled.testBit s.id
    if available then enabled := enabled+1
    if !inProj cfg.shown v then
      if available then hidden := true
      continue
    let low := literal cfg v (decide (s.lit < 0))
    off := off*low.mass
    visible := product visible (if available then unconstrained cfg v else low)
  let full := 2^enabled-1
  if hidden then return { visible with full }
  return ⟨full,visible.visible-1,⟨visible.mass.re-off.re,visible.mass.im-off.im⟩⟩

abbrev States := HashMap Nat Counts

def step (cfg : Config) (states : States) (layer : Layer) : M States := do
  let h ← histogram cfg layer.block
  let cost := layer.finish.foldl (fun k row => k+1+row.size) 1
  charge (states.size*h.size*cost)
  let entries := h.toList
  let mut out : States := {}
  for (disabled,z) in states.toList do
    for (f,w) in entries do
      let [(0,bad)] := f | failure
      let allBad := disabled ||| bad
      let mut amount := product z w
      for row in layer.finish do
        amount := product amount (choices cfg row allBad)
        if amount.full == 0 then break
      if amount.full == 0 then continue
      let key := allBad ^^^ (allBad &&& layer.erase)
      out := out.insert key (branches true (out.findD key zero) amount)
      guard (out.size ≤ 65536)
  modify fun s => { s with peak := max s.peak out.size }
  return out

def evaluate (cfg : Config) (p : Plan) : M Counts := do
  let mut states : States := ({} : States).insert p.initial one
  for l in p.layers do
    states ← step cfg states l
    if states.isEmpty then return zero
  let some z := states.find? 0 | failure
  guard (states.size == 1)
  return p.free.foldl (fun a v => product a (unconstrained cfg v)) z

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let cost := 1+inputWork i+i.vars
  guard (i.vars ≤ 200000 && cost < fuel && i.cnf.length ≤ 150000)
  let rs ← normalize i
  guard (!rs.any List.isEmpty && rs.all fun r => r.length ≤ 128)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let freq := frequencies rs
  let mut left := fuel-cost
  for (t,w) in [(2,2),(1,2),(2,3),(1,3)] do
    guard (left ≥ 8*cost)
    left := left-8*cost
    let some sys := candidates rs freq t w | continue
    let some p := plan i.vars cfg sys | continue
    let some (z,s) := (evaluate cfg p).run { left } | none
    let a : Answer := match i.weights with
      | none => ⟨z.full,z.visible,z.mass,1⟩
      | some weight => ⟨z.full,z.visible,weight.scale*z.mass,weight.total i.vars (inProj cfg.shown)⟩
    return (a,s!"bridges {p.links} selectors {p.num} blocks {p.layers.size-1} peak {s.peak} assignments {s.choices} threshold {t} used {fuel-s.left}")
  none

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Selectors
