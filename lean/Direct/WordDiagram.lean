-- SPDX-License-Identifier: MIT
import Direct.Circuit

/- Reduced ordered binary diagrams over source bits. A word is a list of
roots in one arena. Only exact root equality merges operator outcomes. -/
namespace Direct.Words.Diagram
open Lean

structure Node where
  level : Nat
  low : Nat
  high : Nat
  deriving Inhabited

structure Arena where
  left : Nat
  nodes : Array Node := #[]
  unique : HashMap (Nat × Nat × Nat) Nat := {}
  memo : HashMap (Nat × Nat × Nat) Nat := {}
  counts : HashMap Nat Nat := {}
  deriving Inhabited

abbrev M := StateT Arena Option

def fork (v l h : Nat) : M Nat := do
  if l == h then return l
  let st ← get
  if let some k := st.unique.find? (v,l,h) then return k
  let k := st.nodes.size
  guard (k < 400000 && st.left > 0)
  set { st with left := st.left-1, nodes := st.nodes.push ⟨v,l,h⟩,
                unique := st.unique.insert (v,l,h) k }
  return k

/-- 0 and 1 are the Boolean constants. Each source reserves consecutive
positive and negative literal IDs before the first gate is evaluated. -/
def start (levels fuel : Nat) : Option Arena := do
  guard (levels ≤ 128)
  let mut st : Arena := { left := fuel, nodes := #[⟨levels,0,0⟩,⟨levels,1,1⟩] }
  for k in [:levels] do
    let (_,s) ← (fork k 0 1).run st
    let (_,s') ← (fork k 1 0).run s
    st := s'
  return st

/-- Operations 0, 1, 2 are conjunction, disjunction and exclusive OR. -/
partial def combine (op x y : Nat) : M Nat := do
  guard ((← get).left > 0)
  modify fun s => { s with left := s.left-1 }
  let a := min x y
  let b := max x y
  if a == b then return if op == 2 then 0 else a
  if a == 0 then return if op == 0 then 0 else b
  if a == 1 && op != 2 then return if op == 0 then b else 1
  let key := (op,a,b)
  if let some r := (← get).memo.find? key then return r
  let u := (← get).nodes[a]!
  let v := (← get).nodes[b]!
  let k := min u.level v.level
  let lo ← combine op (if k == u.level then u.low else a) (if k == v.level then v.low else b)
  let hi ← combine op (if k == u.level then u.high else a) (if k == v.level then v.high else b)
  let r ← fork k lo hi
  if (← get).memo.size < 600000 then modify fun s => { s with memo := s.memo.insert key r }
  return r

def orient (x : Int) (v : Nat) : M Nat :=
  if x < 0 then combine 2 1 v else pure v

def evaluate (steps : Array Circuit.Gate) (inputs : Array (List Int)) (output : List Int)
    (init : Array Nat) (args : List (List Nat)) : M (List Nat) := do
  guard (args.length == inputs.size)
  let mut values := init
  for (port,word) in inputs.toList.zip args do
    guard (port.length == word.length)
    for (x,z) in port.zip word do values := values.set! x.natAbs (← orient x z)
  for g in steps do
    let mut z := 0
    for term in g.terms do
      let mut a := 1
      for x in term do a ← combine 0 a (← orient x values[x.natAbs]!)
      z ← combine 1 z a
    values := values.set! g.out.natAbs (← orient g.out z)
  output.mapM fun x => orient x values[x.natAbs]!

partial def solutions (id : Nat) : M Nat := do
  if id < 2 then return id
  if let some n := (← get).counts.find? id then return n
  guard ((← get).left > 0)
  modify fun s => { s with left := s.left-1 }
  let node := (← get).nodes[id]!
  let mut n := 0
  for child in [node.low,node.high] do
    let level := (← get).nodes[child]!.level
    n := n+((← solutions child) <<< (level-node.level-1))
  modify fun st => { st with counts := st.counts.insert id n }
  return n

def score (word target : List Nat) : M Nat := do
  guard (word.length == target.length)
  let mut root := 1
  for (x,y) in word.zip target do
    root ← combine 0 root (← combine 2 1 (← combine 2 x y))
    if root == 0 then return 0
  return (← solutions root) <<< (← get).nodes[root]!.level
end Direct.Words.Diagram
