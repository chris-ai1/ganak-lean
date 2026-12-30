-- SPDX-License-Identifier: MIT
import Direct.Obligations

/- Paired-coordinate selector search based on selector/selector_{sweep,
search,tables}.hpp. A private coordinate permits left, right, or both.
A true selector requires a collection of sides to be present. Their union
is the hull of all chosen points. Intersections of forbidden events have
the same representation, including partially specified points. -/
namespace Direct.Hulls
open Lean Certify Search Obligations

structure Encoding where
  pairs : List (Nat × Nat) := []
  forbid : List Nat := []
  targets : Array Nat
  bridges : List (List Nat) := []
  free : List Nat := []
deriving Inhabited

def bit (v : Nat) := 2^(v-1)

def decode (n : Nat) (rs : Rows) : Option Encoding := do
  let mut positive := []
  let mut negative := []
  let mut targets := Array.replicate (n+1) 0
  let mut used := Array.replicate (n+1) false
  for r in rs do
    guard (!r.isEmpty && r.length ≤ 128)
    for x in r do used := used.set! x.natAbs true
    if r.all (· > 0) then positive := r.map Int.natAbs :: positive
    else if r.all (· < 0) then negative := r.map Int.natAbs :: negative
    else
      let [a,b] := r | none
      let x := (min a b).natAbs
      let y := (max a b).natAbs
      targets := targets.modify x (· ||| bit y)
  let mut seen := Array.replicate (n+1) false
  let mut pairs := []
  let mut bridges := []
  let mut sides := 0
  for r in positive do
    for v in r do
      guard (!seen[v]!)
      seen := seen.set! v true
    if r.all (fun v => targets[v]! != 0) then
      bridges := r :: bridges
    else
      let [a,b] := r | none
      guard (targets[a]! == 0 && targets[b]! == 0)
      pairs := (a,b) :: pairs
      sides := sides ||| bit a ||| bit b
  guard (!bridges.isEmpty && !pairs.isEmpty)
  let mut free := []
  for v in [1:n+1] do
    if !used[v]! then free := v :: free
    else guard (seen[v]! && targets[v]! &&& sides == targets[v]!)
  let mut forbid := []
  for r in negative do
    let mask := r.foldl (fun m v => m ||| bit v) 0
    guard (mask &&& sides == mask)
    forbid := mask :: forbid
  return ⟨pairs,forbid,targets,bridges,free⟩

abbrev States := HashMap Nat Counts

def push (h : States) (k : Nat) (z : Counts) : States :=
  h.insert k (branches true (h.getD k zero) z)

/-- The extra high bit records whether the current bridge has a
witness. A second selector can cover a point already in the hull.
It remains a separate Boolean assignment and keeps its literal price. -/
def witnesses (cfg : Config) (e : Encoding) : M States := do
  let marker := 2^e.targets.size
  let mut states : States := ({} : States).insert 0 one
  for row in e.bridges do
    for v in row do
      charge (states.size*(e.forbid.length+3))
      let mut next : States := {}
      let low := literal cfg v false
      let high := literal cfg v true
      for (m,z) in states.toList do
        next := push next m (product z low)
        let on := m ||| e.targets[v]! ||| marker
        if !e.forbid.any (fun f => on &&& f == f) then
          next := push next on (product z high)
      guard (next.size ≤ 65536)
      states := next
      modify fun s => { s with peak := max s.peak next.size }
    let mut live : States := {}
    for (m,z) in states.toList do
      if m &&& marker != 0 then live := live.insert (m ^^^ marker) z
    states := live
    if states.isEmpty then break
  return states

abbrev Signed := HashMap Nat Int

def addTerm (h : Signed) (m : Nat) (k : Int) : Signed :=
  let v := h.getD m 0+k
  if v == 0 then h.erase m else h.insert m v

/-- Inclusion-exclusion over inadmissible points. Terms with identical
required sides coalesce, even across different outer witness hulls. -/
def avoid (e : Encoding) : M Signed := do
  let mut terms : Signed := ({} : Signed).insert 0 1
  for f in e.forbid do
    charge (terms.size+1)
    let old := terms.toList
    for (m,k) in old do terms := addTerm terms (m ||| f) (-k)
    guard (terms.size ≤ 65536)
  return terms

def complete (cfg : Config) (pairs : List (Nat × Nat)) (mask : Nat) : Counts := Id.run do
  let mut z := one
  for (a,b) in pairs do
    let hi := literal cfg a true
    let hj := literal cfg b true
    let mut choices := product hi hj
    if mask &&& bit a == 0 then choices := branches true choices (product (literal cfg a false) hj)
    if mask &&& bit b == 0 then choices := branches true choices (product hi (literal cfg b false))
    z := product z choices
  return z

def evaluate (cfg : Config) (e : Encoding) : M Counts := do
  let states ← witnesses cfg e
  if states.isEmpty then return zero
  let terms ← avoid e
  charge (states.size*terms.size)
  let mut cache : HashMap Nat Counts := {}
  let mut total : Int := 0
  let mut mass := Gauss.zero
  let es := terms.toList
  for (h,w) in states.toList do
    for (f,k) in es do
      let m := h ||| f
      let mut z := cache.getD m zero
      if !cache.contains m then
        charge (1+e.pairs.length)
        z := complete cfg e.pairs m
        if cache.size < 100000 then cache := cache.insert m z
      total := total+k*Int.ofNat (w.full*z.full)
      mass := mass + (⟨k,0⟩ : Gauss)*w.mass*z.mass
  guard (total ≥ 0)
  modify fun s => { s with choices := states.size, families := terms.size, alternatives := cache.size }
  let base : Counts := ⟨total.toNat,total.toNat,mass⟩
  return e.free.foldl (fun z v => product z (unconstrained cfg v)) base

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let cost := 4*(1+i.vars+inputWork i)
  guard (i.vars ≤ 4096 && i.cnf.length ≤ 150000 && cost < fuel)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  for v in [1:i.vars+1] do guard (inProj cfg.shown v)
  let e ← decode i.vars (← normalize i)
  let (a,t) ← (evaluate cfg e).run { left := fuel-cost }
  let z : Answer := match i.weights with
    | none => ⟨a.full,a.visible,a.mass,1⟩
    | some w => ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
  return (z,s!"pairs {e.pairs.length} bridges {e.bridges.length} hulls {t.choices} intersections {t.families} cached {t.alternatives} peak {t.peak} used {fuel-t.left}")

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Hulls
