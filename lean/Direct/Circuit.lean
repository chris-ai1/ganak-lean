-- SPDX-License-Identifier: MIT
import Direct.Search
import Direct.Input

namespace Direct.Circuit
open Lean Certify Search

/-- Each term is an input cube forcing the signed output. The definition
clause indices are removable only after scheduling this gate. -/
structure Gate where
  out : Int
  deps : List Nat
  terms : Rows
  ids : List Nat
deriving Inhabited

def signal (values : Array Nat) (mask : Nat) (x : Int) : Nat :=
  if x > 0 then values[x.natAbs]! else mask ^^^ values[x.natAbs]!

def evaluate (terms : Rows) (values : Array Nat) (mask : Nat) : Nat :=
  terms.foldl (fun acc t => acc ||| t.foldl
    (fun z x => z &&& signal values mask x) mask) 0

/-- Bit j is the value of coordinate k in assignment j. -/
def column (mask k : Nat) : Nat :=
  let step := 2^(2^k)
  mask / (step+1) * step

/-- Check complementary forcing sets on the whole input cube. This also
admits compact encodings where clauses omit some inputs (e.g. mux). -/
def table (cs : Array (List Int)) (ids : List Nat) (v : Nat) : Option Gate := do
  let mut deps := #[0]
  let mut yes := []
  let mut no := []
  let mut localYes := []
  let mut localNo := []
  for id in ids do
    let mut term := []
    let mut small := []
    let mut pivot := 0
    for x in cs[id]! do
      if x.natAbs == v then
        pivot := x
      else
        if !deps.contains x.natAbs then deps := deps.push x.natAbs
        guard (deps.size ≤ 9)
        let mut j : Int := 0
        for k in [:deps.size] do
          if deps[k]! == x.natAbs then j := k
        small := (if x < 0 then j else -j) :: small
        term := (-x) :: term
    guard (pivot != 0)
    if pivot > 0 then
      localYes := small :: localYes
      yes := term :: yes
    else
      localNo := small :: localNo
      no := term :: no
  let mask := 2^(2^(deps.size-1))-1
  let mut values := #[0]
  for k in [:deps.size-1] do values := values.push (column mask k)
  guard ((evaluate localYes values mask ^^^ evaluate localNo values mask) == mask)
  if yes.length ≤ no.length then return ⟨v,deps.toList.drop 1,yes,ids⟩
  return ⟨-(v : Int),deps.toList.drop 1,no,ids⟩

def pair (x y : Int) := if x < y then (x,y) else (y,x)

def conjunction (bins : HashMap (Int × Int) Nat) (c : List Int) (id : Nat)
    (out : Int) : Option Gate := do
  let mut ids := [id]
  let mut term := []
  for x in c do
    if x == out then continue
    let j ← bins.get? (pair (-out) (-x))
    ids := j :: ids
    term := (-x) :: term
  return ⟨out,term.map Int.natAbs,[term],ids⟩

/-- Prefer explicit Tseitin definitions over ambiguous tables. For a
parity family select one orientation, preferring higher DIMACS numbers. -/
def detect (n : Nat) (cs : Array (List Int)) : Array (Option Gate) := Id.run do
  let mut bins : HashMap (Int × Int) Nat := {}
  let mut groups : HashMap (List Nat) (List Nat) := {}
  let mut triples : HashMap Nat (List Nat) := {}
  let mut defs : Array (Option Gate) := Array.replicate (n+1) none
  for id in [:cs.size] do
    let c := cs[id]!
    if let [a,b] := c then bins := bins.insert (pair a b) id
    if c.length == 3 then
      for x in c do
        triples := triples.insert x.natAbs (id :: triples.getD x.natAbs [])
    if c.length ≥ 2 && c.length ≤ 9 then
      let key := ((c.toArray.map Int.natAbs).qsort (· > ·)).toList
      groups := groups.insert key (id :: groups.getD key [])
  for id in [:cs.size] do
    let c := cs[id]!
    if c.length < 3 || c.length > 128 then continue
    for x in c do
      if defs[x.natAbs]!.isSome then continue
      if let some g := conjunction bins c id x then
        defs := defs.set! x.natAbs (some g)
        break
  for (key,ids) in groups.toList do
    if ids.length < 2^(key.length-1) then continue
    for v in key do
      if defs[v]!.isSome then continue
      if let some g := table cs ids v then
        defs := defs.set! v (some g)
        break
  for (v,ids) in triples.toList do
    if defs[v]!.isSome || ids.length < 4 || ids.length > 24 then continue
    if let some g := table cs ids v then
      -- Single-scope triples already had an orientation opportunity.
      if g.deps.length > 2 then defs := defs.set! v (some g)
  return defs

structure Plan where
  steps : Array Gate
  leaves : Array Nat
  tests : Rows

/-- Kahn traversal. Unresolved cycles stay in the CNF and their outputs
become ordinary leaves. Even overlapping definitions are safe because
every removed clause follows from at least one scheduled equality. -/
def compile (n : Nat) (rows : Rows) : Option Plan := do
  let cs := rows.toArray
  let defs := detect n cs
  let mut need := Array.replicate (n+1) 0
  let mut uses := Array.replicate (n+1) []
  let mut queue := #[]
  for v in [1:n+1] do
    if let some g := defs[v]! then
      need := need.set! v g.deps.length
      for u in g.deps do uses := uses.modify u (v :: ·)
    else queue := queue.push v
  let mut used := Array.replicate cs.size false
  let mut steps := #[]
  let mut leaves := #[]
  for j in [:n] do
    if j ≥ queue.size then break
    let v := queue[j]!
    if let some g := defs[v]! then
      steps := steps.push g
      for id in g.ids do used := used.set! id true
    for w in uses[v]! do
      need := need.modify w (·-1)
      if need[w]! == 0 then queue := queue.push w
  guard (!steps.isEmpty)
  for v in [1:n+1] do
    if defs[v]!.isNone || need[v]! > 0 then leaves := leaves.push v
  let mut tests := #[]
  for id in [:cs.size] do
    if !used[id]! then tests := tests.push cs[id]!
  return ⟨steps,leaves,tests.toList⟩

/-- Pairwise sums of adjacent bit fields, up to 8192 lanes. -/
def pop (bits : Nat) (masks : Array Nat) : Nat := Id.run do
  let mut z := bits
  let mut d := 1
  for m in masks do
    z := (z &&& m) + ((z >>> d) &&& m)
    d := d*2
  return z

/-- Only outputs depending on hidden roots can distinguish two witnesses
for the same visible roots. Unequally weighted visible outputs must also
be evaluated, even when no clause tests them. -/
def support (i : Input) (p : Plan) : Counts × Array Nat × Array Bool × List Gate × Nat := Id.run do
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let mut live := Array.replicate (i.vars+1) false
  let mut hidden := Array.replicate (i.vars+1) false
  let mut scalar := one
  let mut observe := #[]
  for v in p.leaves do hidden := hidden.set! v (!inProj cfg.shown v)
  for g in p.steps do
    let v := g.out.natAbs
    let h := g.deps.any (fun u => hidden[u]!)
    hidden := hidden.set! v h
    if !inProj cfg.shown v then continue
    let mut keep := h
    if let some w := i.weights then
      if w.weights v true != w.weights v false then keep := true
    if keep then
      observe := observe.push v
      live := live.set! v true
    else scalar := product scalar (literal cfg v true)
  for c in p.tests do
    for x in c do live := live.set! x.natAbs true
  let mut steps := []
  let mut work := volume p.tests
  for g in p.steps.reverse do
    if live[g.out.natAbs]! then
      steps := g :: steps
      work := work+volume g.terms
      for u in g.deps do live := live.set! u true
  return (scalar,observe,live,steps,work)

structure Program where
  scalar : Counts
  observe : Array Nat
  steps : List Gate
  work : Nat
  roots : Array Nat
  injective : Bool

def prepare (i : Input) (p : Plan) : Program := Id.run do
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let (s,o,live,steps,work) := support i p
  let mut scalar := s
  let mut observe := o
  let mut roots := #[]
  let mut injective := true
  let mut freeShown := 0
  let mut freeHidden := 0
  for v in p.leaves do
    if live[v]! then
      roots := roots.push v
      if inProj cfg.shown v then observe := observe.push v
      else injective := false
    else if i.weights.isSome then scalar := product scalar (unconstrained cfg v)
    else if inProj cfg.shown v then freeShown := freeShown+1
    else freeHidden := freeHidden+1
  let free := 2^freeShown
  scalar := product scalar ⟨free * 2^freeHidden,free,⟨free,0⟩⟩
  return ⟨scalar,observe,steps,work,roots,injective⟩

def simulate (b width mask : Nat) (roots : Array Nat) (steps : List Gate)
    (tests : Rows) (start : Array Nat) : Array Nat × Nat := Id.run do
  let mut values := start
  for k in [width:roots.size] do
    values := values.set! roots[k]! (if b.testBit (k-width) then mask else 0)
  for g in steps do
    let z := evaluate g.terms values mask
    values := values.set! g.out.natAbs (if g.out > 0 then z else mask ^^^ z)
  let mut valid := mask
  for c in tests do
    valid := valid &&& c.foldl (fun z x => z ||| signal values mask x) 0
    if valid == 0 then break
  return (values,valid)

def count (i : Input) (p : Plan) (fuel : Nat) : Option Counts := do
  let ⟨scalar,observe,steps,work,roots,injective⟩ := prepare i p
  guard (roots.size ≤ 35)
  let width := min 13 roots.size
  let lanes := 2^width
  let blocks := 2^(roots.size-width)
  let bulk := injective && i.weights.isNone
  let perLane := if bulk then 0 else 1+observe.size
  guard (blocks*(roots.size+work+width+1+perLane*lanes) ≤ fuel)
  let mask := 2^lanes-1
  let mut values := Array.replicate (i.vars+1) 0
  let mut masks := #[]
  for k in [:width] do
    let col := column mask k
    values := values.set! roots[k]! col
    masks := masks.push (mask ^^^ col)
  let mut images : HashMap Nat Unit := {}
  let mut full := 0
  let mut visible := 0
  let mut mass := Gauss.zero
  for b in [:blocks] do
    let (vs,valid) := simulate b width mask roots steps p.tests values
    values := vs
    if valid == 0 then continue
    full := full+pop valid masks
    if bulk then continue
    for j in [:lanes] do
      if !valid.testBit j then continue
      let mut key := 0
      let mut term := Gauss.one
      for v in observe do
        let bit := values[v]!.testBit j
        if !injective then key := 2*key + if bit then 1 else 0
        if let some w := i.weights then term := term*w.weights v bit
      if !injective then
        if images.contains key then continue
        guard ((images.size+1)*(1+observe.size/64) ≤ 2000000)
        images := images.insert key ()
      visible := visible+1
      mass := mass+term
  if bulk then return product scalar ⟨full,full,⟨full,0⟩⟩
  return product scalar ⟨full,visible,mass⟩

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 200000 && i.vars < fuel)
  let raw := inputWork i
  let setup := 32*(1+i.vars+raw)
  guard (setup < fuel && raw ≤ 5000000 && i.cnf.length ≤ 1000000)
  let rows ← normalize i
  let p ← compile i.vars rows
  let a ← count i p (fuel-setup)
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj i.shown)⟩

end Direct.Circuit
