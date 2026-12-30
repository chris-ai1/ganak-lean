-- SPDX-License-Identifier: MIT
import Direct.Circuit

/- Reduced ordered diagrams for signed thresholds and sufficient conflicts.
Bits of both the support and center masks follow the order of the shown
coordinates. The diagram itself uses one-based levels. -/
namespace Direct.Distance
open Lean Certify Search

structure Node where
  level : Nat
  low : Nat
  high : Nat
  models : Nat
  support : Nat
deriving Inhabited

structure Arena where
  left : Nat
  nodes : Array Node
  unique : HashMap (Nat × Nat × Nat) Nat := {}
  memo : HashMap (Bool × Nat × Nat) Nat := {}
  dual : HashMap Nat Nat := {}

def initial (n fuel : Nat) : Arena :=
  {left := fuel,nodes := #[⟨n+1,0,0,0,0⟩,⟨n+1,1,1,1,0⟩]}

abbrev M := StateT Arena Option

def charge (n : Nat) : M Unit := do
  let s ← get
  guard (n ≤ s.left)
  set {s with left := s.left-n}

def make (v l h : Nat) : M Nat := do
  if l == h then return l
  charge 8
  let s ← get
  if let some j := s.unique.get? (v,l,h) then return j
  let j := s.nodes.size
  guard (j < 250000)
  let a := s.nodes[l]!
  let b := s.nodes[h]!
  guard (v > 0 && v < min a.level b.level)
  let sat := (a.models <<< (a.level-v-1)) + (b.models <<< (b.level-v-1))
  let support := a.support ||| b.support ||| 2^(v-1)
  let node := (⟨v,l,h,sat,support⟩ : Node)
  set {s with nodes := s.nodes.push node, unique := s.unique.insert (v,l,h) j}
  return j

partial def invert (j : Nat) : M Nat := do
  charge 1
  if j < 2 then return 1-j
  if let some k := (← get).dual.get? j then return k
  let x := (← get).nodes[j]!
  let k ← make x.level (← invert x.low) (← invert x.high)
  modify fun s => {s with dual := (s.dual.insert j k).insert k j}
  return k

partial def combine (either : Bool) (x y : Nat) : M Nat := do
  charge 1
  let a := min x y
  let b := max x y
  if a == b then return a
  if a == 0 then return if either then b else 0
  if a == 1 then return if either then 1 else b
  let key := (either,a,b)
  if let some j := (← get).memo.get? key then return j
  let p := (← get).nodes[a]!
  let q := (← get).nodes[b]!
  let v := min p.level q.level
  let l ← combine either (if p.level == v then p.low else a) (if q.level == v then q.low else b)
  let h ← combine either (if p.level == v then p.high else a) (if q.level == v then q.high else b)
  let j ← make v l h
  guard ((← get).memo.size < 500000)
  modify fun s => {s with memo := s.memo.insert key j}
  return j

def literalNode (id : Nat) (x : Int) : M Nat := do
  if x < 0 then return ← invert id
  return id

def gateNode (ids : Array Nat) (g : Circuit.Gate) : M Nat := do
  let mut root := 0
  for term in g.terms do
    let mut clause := 1
    for x in term do
      clause ← combine false clause (← literalNode ids[x.natAbs]! x)
    root ← combine true root clause
  literalNode root g.out

/-- Infer a proposed orientation from one reachable fork per level.
A genuine threshold is unate. The branch with more models must be the
hit branch. The subsequent path calculation certifies the proposal. -/
def orientation (root : Nat) : M Nat := do
  let nodes := (← get).nodes
  charge (root+1)
  let mut seen := (Array.replicate (root+1) false).set! root true
  let mut center := 0
  let mut fixed := 0
  for k in [:root-1] do
    let j := root-k
    if !seen[j]! then continue
    let t := nodes[j]!
    seen := (seen.set! t.low true).set! t.high true
    if fixed.testBit (t.level-1) then continue
    fixed := fixed + 2^(t.level-1)
    let l := nodes[t.low]!
    let h := nodes[t.high]!
    if (l.models <<< (l.level-t.level)) > (h.models <<< (h.level-t.level)) then
      center := center + 2^(t.level-1)
  return center

/-- Count the minimum disagreements required to reach a specified terminal.
Skipped variables are free to agree with the center. -/
def distance (root center target : Nat) : M Nat := do
  let nodes := (← get).nodes
  charge (1+root)
  let inf := nodes[0]!.level
  let mut costs := if target == 0 then #[0,inf] else #[inf,0]
  for j in [2:root+1] do
    let t := nodes[j]!
    let l := costs[t.low]!
    let h := costs[t.high]!
    costs := costs.push (if center.testBit (t.level-1) then min (1+l) h else min l (1+h))
  return costs[root]!

structure Test where
  support : Nat
  center : Nat
  required : Nat
  residual : List Int
deriving Inhabited

/-- Every accepting path needs at least k hits. Every rejecting path
needs at least n-k+1 misses. Together these prove the exact predicate. -/
def candidate (root : Nat) (residual : List Int) : M (Option Test) := do
  guard (root > 1)
  let nodes := (← get).nodes
  let support := nodes[root]!.support
  let mut width := 0
  for j in [:nodes[0]!.level-1] do
    if support.testBit j then width := width+1
  let center ← orientation root
  let k ← distance root center 1
  let missing ← distance root (center ^^^ support) 0
  if k + missing != width+1 then return none
  return some ⟨support,center,k,residual⟩

def threshold (root : Nat) (residual : List Int) : M Test := do
  let some test ← candidate root residual | failure
  return test

end Direct.Distance
