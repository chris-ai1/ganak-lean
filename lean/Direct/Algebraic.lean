-- SPDX-License-Identifier: MIT
import Direct.Elimination

/- Bucket contraction with reduced ordered algebraic decision diagrams.
See direct_count/elimination/diagram.hpp. Leaves retain three observables
so a zero price never turns a feasible projection into a contradiction. -/
namespace Direct.Algebraic
open Lean Certify Search

inductive Node where
  | leaf (value : Counts)
  | fork (level low high : Nat)
deriving Inhabited

structure Arena where
  left : Nat
  nodes : Array Node := #[]
  constants : HashMap (Nat × Nat × Int × Int) Nat := {}
  unique : HashMap (Nat × Nat × Nat) Nat := {}
  memo : HashMap (Nat × Nat × Nat) Nat := {}
  hits : Nat := 0
  reuse : Nat := 0
  bits : Nat := 0
deriving Inhabited

abbrev M := StateT Arena Option

def charge (n : Nat) : M Unit := do
  let s ← get
  guard (s.left ≥ n)
  set { s with left := s.left-n }

def leaf (a : Counts) : M Nat := do
  let k := (a.full,a.visible,a.mass.re,a.mass.im)
  let bits := a.full.log2+a.visible.log2+a.mass.re.natAbs.log2+a.mass.im.natAbs.log2+4
  charge (1+bits/64)
  let s ← get
  if let some id := s.constants.get? k then return id
  let id := s.nodes.size
  guard (id < 400000 && s.bits+bits ≤ 100000000)
  set { s with nodes := s.nodes.push (.leaf a), constants := s.constants.insert k id, bits := s.bits+bits }
  return id

def fork (v l h : Nat) : M Nat := do
  charge 1
  if l == h then return l
  let s ← get
  if let some id := s.unique.get? (v,l,h) then
    set { s with reuse := s.reuse+1 }
    return id
  let id := s.nodes.size
  guard (id < 400000)
  set { s with nodes := s.nodes.push (.fork v l h), unique := s.unique.insert (v,l,h) id }
  return id

def level : Node → Nat
  | .leaf _ => 200001
  | .fork v _ _ => v

def splitAtLevel (id v : Nat) : M (Nat × Nat) := do
  match (← get).nodes[id]! with
  | .fork w l h =>
    guard (w ≥ v)
    return if w == v then (l,h) else (id,id)
  | _ => return (id,id)

/-- op 0 multiplies factors, 1 sums visible alternatives, 2 takes
existence for the visible count while adding hidden multiplicities. -/
partial def combine (op x y depth : Nat) : M Nat := do
  charge 1
  guard (depth < 512)
  let a := min x y
  let b := max x y
  if op == 0 then
    if a == 0 then return 0
    if a == 1 then return b
  if a == 0 && op == 1 then return b
  let key := (op,a,b)
  if let some id := (← get).memo.get? key then
    modify fun s => { s with hits := s.hits+1 }
    return id
  let u := (← get).nodes[a]!
  let w := (← get).nodes[b]!
  let id ← match u,w with
    | .leaf l,.leaf r => leaf (if op == 0 then product l r else branches (op == 1) l r)
    | _,_ => do
      let v := min (level u) (level w)
      let (l,h) ← splitAtLevel a v
      let (p,q) ← splitAtLevel b v
      let low ← combine op l p (depth+1)
      let high ← combine op h q (depth+1)
      fork v low high
  if (← get).memo.size < 600000 then
    modify fun s => { s with memo := s.memo.insert key id }
  return id

def clause (rank : Array Nat) (row : List Int) : M Nat := do
  let mut root := 0
  for x in row.toArray.qsort (fun x y => rank[x.natAbs]! > rank[y.natAbs]!) do
    let j := rank[x.natAbs]!
    root ← if x > 0 then fork j root 1 else fork j 1 root
  return root

def contract (cfg : Config) (v k : Nat) (bucket : List Nat) : M Nat := do
  if bucket.isEmpty then return ← leaf (unconstrained cfg v)
  let mut a ← leaf (literal cfg v false)
  let mut b ← leaf (literal cfg v true)
  for root in bucket do
    let (l,h) ← splitAtLevel root k
    a ← combine 0 a l 0
    b ← combine 0 b h 0
  combine (if inProj cfg.shown v then 1 else 2) a b 0

def evaluate (cfg : Config) (rank seq : Array Nat) (rs : Rows) : M Counts := do
  let _ ← leaf zero
  let _ ← leaf one
  let mut buckets := Array.replicate seq.size ([] : List Nat)
  for row in rs do
    let id ← clause rank row
    if id == 0 then return zero
    let j := level (← get).nodes[id]!
    guard (j < seq.size)
    buckets := buckets.modify j (id :: ·)
  let mut scalar := one
  for k in [:seq.size] do
    let id ← contract cfg seq[k]! k buckets[k]!
    buckets := buckets.set! k []
    match (← get).nodes[id]! with
    | .leaf c =>
      if c.full == 0 then return zero
      scalar := product scalar c
    | .fork j _ _ =>
      guard (k < j && j < seq.size)
      buckets := buckets.modify j (id :: ·)
  return scalar

def measure (i : Input) (fuel : Nat) : Option (Answer × String × Nat) := do
  let base := inputWork i + i.vars + 1
  guard (i.vars ≤ 200000 && base < fuel && i.cnf.length ≤ 500000)
  let rs ← normalize i
  let cfg : Config := ⟨i.shown,i.weights⟩
  let cap := (fuel-base)/3
  let plan := Order.eliminate i.vars rs cap
  let order := plan.getD ⟨#[],Array.replicate (i.vars+1) #[],0,0⟩
  let (rank,seq) ← Tables.sequence i cfg order
  let (z,s) ← (evaluate cfg rank seq rs).run { left := fuel-base-cap+order.left }
  let a : Answer := match i.weights with
    | none => ⟨z.full,z.visible,z.mass,1⟩
    | some w => ⟨z.full,z.visible,w.scale*z.mass,w.total i.vars (inProj cfg.shown)⟩
  return (a,s!"nodes {s.nodes.size} leaves {s.constants.size} reused {s.reuse} applyHits {s.hits} used {fuel-s.left}",fuel-s.left)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let (a,t,_) ← measure i fuel
  return (a,t)

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Algebraic
