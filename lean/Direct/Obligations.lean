-- SPDX-License-Identifier: MIT
import Direct.Requests

namespace Direct.Obligations
open Lean Certify Search Requests

/-- Each alternative is (already supplied, requested and still missing).
A family gives all ways one visible assignment can meet future requests.
Hidden choices cannot be ORed together across incompatible witnesses. -/
abbrev Signature := Nat × Nat
abbrev Family := List Signature
abbrev Histogram := HashMap Family Counts

def dominates (a b : Signature) : Bool :=
  a.1 &&& b.1 == b.1 && a.2 &&& b.2 == a.2

def includeState (xs : Family) (v : Signature) : Family :=
  if xs.any (fun w => dominates w v) then xs
  else v :: xs.filter (fun w => !dominates v w)

def canonical (xs : Family) :=
  (xs.toArray.qsort (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))).toList

def add (h : Histogram) (f : Family) (z : Counts) : Histogram :=
  h.insert f (branches true (h.findD f zero) z)

structure Meter where
  left : Nat
  peak : Nat := 0
  choices : Nat := 0
  families : Nat := 0
  alternatives : Nat := 0
deriving Inhabited

abbrev M := StateT Meter Option

def charge (n : Nat) : M Unit := do
  let s ← get
  guard (n ≤ s.left)
  set { s with left := s.left-n }

def signature (b : Block) (yes no : Nat) : Signature := Id.run do
  let mut given := 0
  let mut need := b.start
  for (tag,f) in b.suppliers do
    if f.hit yes no then given := given ||| tag
  for (tag,f) in b.guards do
    if !f.hit yes no then need := need ||| tag
  return (given,need ^^^ (need &&& given))

def price (cfg : Config) (vs : Array Nat) (image : Nat) : Gauss := Id.run do
  if cfg.weights.isNone then return .one
  let mut mass := Gauss.one
  for j in [:vs.size] do
    mass := mass * (literal cfg vs[j]! (image.testBit j)).mass
  return mass

/-- Use a forced extension if any local clause has only one unset bit.
Every other branch partitions assignments by the least unset variable. -/
def children (b : Block) (yes no rest : Nat) : List (Nat × Nat) := Id.run do
  for f in b.rows do
    if f.hit yes no then continue
    let bits := (f.yes ||| f.no) &&& rest
    if bits == 0 then return []
    if bits &&& (bits-1) == 0 then
      if f.yes &&& bits != 0 then return [(yes ||| bits,no)]
      return [(yes,no ||| bits)]
  if rest == 0 then return []
  let bit := rest ^^^ (rest &&& (rest-1))
  return [(yes ||| bit,no),(yes,no ||| bit)]

def histogram (cfg : Config) (b : Block) : M Histogram := do
  let allBits := 2^b.vars.size-1
  let mut visible := 0
  for j in [:b.vars.size] do
    if inProj cfg.shown b.vars[j]! then visible := visible ||| 2^j
  let mut states : Histogram := {}
  let mut projected : HashMap Nat Family := {}
  let mut tasks := [((0,0) : Nat × Nat)]
  let cost := 1+b.rows.length+b.suppliers.length+b.guards.length+b.vars.size
  for _ in [:(← get).left+1] do
    let (yes,no) :: todo := tasks | break
    tasks := todo
    charge cost
    let rest := allBits ^^^ (yes ||| no)
    if rest != 0 then
      tasks := children b yes no rest ++ tasks
      continue
    if !b.rows.all (fun f => f.hit yes no) then continue
    let key := signature b yes no
    modify fun s => { s with choices := s.choices+1 }
    if visible == allBits then
      states := add states [key] ⟨1,1,price cfg b.vars yes⟩
    else
      -- Full counts are linear and need no witness suppression.
      states := add states [key] ⟨1,0,.zero⟩
      let v := yes &&& visible
      let old := projected.findD v []
      charge (old.length+1)
      let f := includeState old key
      guard (f.length ≤ 256)
      projected := projected.insert v f
    guard (states.size ≤ 65536 && projected.size ≤ 131072)
  guard tasks.isEmpty
  for (v,f) in projected.toList do
    charge (b.vars.size+f.length*(1+f.length.log2))
    states := add states (canonical f) ⟨0,1,price cfg b.vars v⟩
    modify fun s => { s with families := s.families+1, alternatives := max s.alternatives f.length }
  return states

def combine (xs ys : Family) (stop : Nat) : M Family := do
  let mut out := []
  for (s,r) in xs do
    for (t,u) in ys do
      charge (1+out.length)
      let given := s ||| t
      let need := r ||| u
      let missing := need ^^^ (given &&& need)
      if missing &&& stop != 0 then continue
      out := includeState out (given ^^^ (given &&& stop),missing)
      guard (out.length ≤ 256)
  return canonical out

def foldBlock (h localStates : Histogram) (stop : Nat) : M Histogram := do
  charge (h.size*localStates.size)
  let mut out : Histogram := {}
  let options := localStates.toList
  for (xs,a) in h.toList do
    for (ys,b) in options do
      let z := product a b
      if z.full == 0 && z.visible == 0 then continue
      let f ← combine xs ys stop
      if !f.isEmpty then out := add out f z
      guard (out.size ≤ 65536)
  modify fun s => { s with peak := max s.peak out.size }
  return out

def evaluate (cfg : Config) (plan : Plan) : M Counts := do
  let mut h : Histogram := ({} : Histogram).insert [(0,0)] one
  for b in plan.blocks do
    let localStates ← histogram cfg b
    h ← foldBlock h localStates b.stop
    if h.isEmpty then return zero
  guard (h.size == 1)
  let some z := h.find? [(0,0)] | failure
  return plan.free.foldl (fun c v => product c (unconstrained cfg v)) z

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.vars ≤ 200000 && inputWork i+i.vars < fuel)
  let rows ← normalize i
  guard (!rows.any List.isEmpty && rows.length ≤ 250000 && rows.all fun c => c.length ≤ 128)
  let cfg : Config := ⟨i.shown,i.weights⟩
  let cost := 1+4*i.vars+inputWork i+rows.foldl (fun z c => z+10*c.length*c.length) 0
  guard (cost ≤ 50000000)
  let mut left := fuel
  for width in [3,4,6,8,2] do
    guard (cost ≤ left)
    left := left-cost
    let some s := divide i.vars rows cfg width | continue
    let some p := Requests.compile s | continue
    let some (z,t) := (evaluate cfg p).run { left } | none
    let a : Answer := match i.weights with
      | none => ⟨z.full,z.visible,z.mass,1⟩
      | some w => ⟨z.full,z.visible,w.scale*z.mass,w.total i.vars (inProj cfg.shown)⟩
    return (a,s!"blocks {p.blocks.size} rows {s.crossing.size} supports {p.supports} guards {p.conditional} lanes {p.width} peak {t.peak} choices {t.choices} families {t.families} alternatives {t.alternatives} used {fuel-t.left}")
  none

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Obligations
