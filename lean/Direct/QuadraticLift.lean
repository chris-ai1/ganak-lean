-- SPDX-License-Identifier: MIT
import Direct.QuadraticForm
import Direct.Affine
import Direct.Inline

namespace Direct.Quadratic
open Lean Certify Search Circuit

abbrev Signals := Array Poly

def signed (p : Signals) (x : Int) : Poly :=
  if x < 0 then complement p[x.natAbs]! else p[x.natAbs]!

/-- Compute the algebraic normal form locally first. In particular a
table specifying XOR should add its input forms, without ever multiplying
their high degree terms together before cancellation. -/
def gateTerms (g : Gate) : Option (List (List Nat)) := do
  let n := g.deps.length
  guard (n ≤ 8)
  let deps := g.deps.toArray
  let mask := 2^(2^n)-1
  let mut columns := #[]
  for j in [:n] do columns := columns.push (column mask j)
  let mut bits := 0
  for term in g.terms do
    let mut z := mask
    for x in term do
      let k ← deps.finIdxOf? x.natAbs
      let v := columns[k.val]!
      z := z &&& (if x > 0 then v else mask ^^^ v)
    bits := bits ||| z
  if g.out < 0 then bits := bits ^^^ mask
  -- Subset Möbius transform in characteristic two.
  for j in [:n] do
    bits := bits ^^^ ((bits <<< (2^j)) &&& columns[j]!)
  let mut terms := []
  for m in [:2^n] do
    if !bits.testBit m then continue
    let mut term := []
    for j in [:n] do
      if m.testBit j then term := deps[j]! :: term
    terms := term :: terms
  return terms

def buildGate (g : Gate) (p : Signals) (fuel : Nat) : Option (Poly × Nat) := do
  let mut left := fuel
  if let [term] := g.terms then
    let mut product := [0]
    for x in term do
      let f := signed p x
      let cost := 1+product.length*f.length
      guard (cost ≤ left)
      left := left-cost
      product := mul product f
    return (if g.out < 0 then complement product else product,left)
  let terms ← gateTerms g
  let mut out := []
  for term in terms do
    let mut product := [0]
    for v in term do
      let cost := 1+product.length*p[v]!.length
      guard (cost ≤ left)
      left := left-cost
      product := mul product p[v]!
    let cost := 1+product.length+out.length
    guard (cost ≤ left)
    left := left-cost
    out := plus out product
  return (out,left)

/-- Tseitin AND nodes for a∧b and ¬a∧¬b feed a negated pair.
The pair computes a⊕b even if the intermediate products have degree
greater than two. Complementing the outer output gives equality. -/
def xorPair (g : Gate) (defs : Array (Option Gate)) (pending : Array Bool)
    (p : Signals) : Option Poly := do
  let [[x,y]] := g.terms | none
  let a ← defs[x.natAbs]!
  let b ← defs[y.natAbs]!
  guard (x == -a.out && y == -b.out)
  let [[u,v]] := a.terms | none
  let [[r,t]] := b.terms | none
  guard ((u == -r && v == -t) || (u == -t && v == -r))
  guard (!pending[u.natAbs]! && !pending[v.natAbs]!)
  let z := plus (signed p u) (signed p v)
  return if g.out < 0 then complement z else z

/-- Substitute a deferred literal x in x ∨ R. Each defining clause
¬x ∨ C contributes R ∨ C. The scheduled definitions are total functions,
so these resolvents are sufficient as well as necessary. Walking the
schedule backwards never introduces an already eliminated variable. -/
def expand (cs : Array (List Int)) (gates : List Gate) (tests : Rows) (fuel : Nat) :
    Option (Rows × Nat) := do
  let mut rs := tests
  let mut left := fuel
  for g in gates do
    let mut next := #[]
    for c in rs do
      guard (1+c.length ≤ left)
      left := left-(1+c.length)
      let some x := c.find? (fun x => x.natAbs == g.out.natAbs) | do
        next := next.push c
        continue
      let rest := c.erase x
      for j in g.ids do
        let d := cs[j]!
        let cost := 1+d.length+rest.length
        guard (cost ≤ left)
        left := left-cost
        if d.contains (-x) then
          if let some clause := Inline.clean (rest ++ d.erase (-x)) then
            next := next.push clause
      guard (next.size ≤ 65536)
    rs := next.toList
  return (rs,left)

structure System where
  equations : List Poly := []
  disjunctions : List (List Poly) := []
  signals : Signals
  left : Nat
  pairs : Nat := 0
  expanded : Nat := 0

def lift (i : Input) (rows : Rows) (plan : Plan) (prog : Program) (fuel : Nat) : Option System := do
  let allowance := min 750000 fuel
  let mut left := allowance
  let mut p : Signals := Array.replicate (i.vars+1) []
  for j in [:prog.roots.size] do p := p.set! prog.roots[j]! [2^j]
  let mut pairs := 0
  let mut defs := Array.replicate (i.vars+1) none
  let mut pending := Array.replicate (i.vars+1) false
  let mut deferred := []
  for g in prog.steps do
    defs := defs.set! g.out.natAbs (some g)
    if let some a := xorPair g defs pending p then
      guard (1+a.length ≤ left)
      left := left-(1+a.length)
      p := p.set! g.out.natAbs a
      continue
    if g.deps.length ≤ 8 && !g.deps.any (fun v => pending[v]!) then
      let (a,rest) ← buildGate g p left
      left := rest
      if a.all quadratic then
        pairs := pairs + (a.filter (fun m => !linear m)).length
        p := p.set! g.out.natAbs a
        continue
    pending := pending.set! g.out.natAbs true
    deferred := g :: deferred
  guard (!prog.observe.any (fun v => pending[v]!))
  let (tests,rest) ← expand rows.toArray deferred plan.tests left
  left := rest
  let mut eqs := []
  let mut disj := []
  let (parities,other) := Affine.extract tests
  for row in parities do
    let mut eq := if row.testBit 0 then [0] else []
    let mut mask := row >>> 1
    for _ in [:16] do
      if mask == 0 then break
      let j := mask.log2
      let a := p[j+1]!
      let cost := 1+a.length+eq.length
      guard (cost ≤ left)
      left := left-cost
      eq := plus eq a
      mask := mask ^^^ 2^j
    guard (mask == 0)
    eqs := eq :: eqs
  for c in other do
    let lits := c.map (signed p)
    -- If the indicator of a failed clause is itself quadratic, impose
    -- its vanishing directly. Otherwise use inclusion-exclusion later.
    let mut bad := [0]
    let mut ok := true
    for a in lits do
      let cost := 1+bad.length*(1+a.length)
      if cost > min left 4096 then
        ok := false
        break
      left := left-cost
      bad := mul bad (complement a)
      if !bad.all quadratic then
        ok := false
        break
    if ok then
      pairs := pairs + (bad.filter (fun m => !linear m)).length
      eqs := bad :: eqs
    else disj := lits :: disj
  return ⟨eqs,disj,p,fuel-(allowance-left),pairs,deferred.length⟩

end Direct.Quadratic
