-- SPDX-License-Identifier: MIT
import Direct.WordLayout

namespace Direct.Words
open Lean
structure Topology where
  drivers : IDs
  owner : Array (Option Nat)
  edges : HashMap Nat (Nat × Nat)
  special : Option Nat
  blocked : List (Nat × Nat)
  deriving Inhabited

def Topology.result (t : Topology) := t.owner.size
def Topology.args (t : Topology) (i : Nat) := (List.range t.owner.size).filter (fun j => t.owner[j]! == some i)

def unique (xs : IDs) : Option Nat := do
  let [x] := xs | none
  return x

/-- Infer a common order of the rank codes from a strict-precedence
relation. Identify all other codes relative to this order by all-different
or enabled equalities. Missing and extra points need a local exclusion. -/
def rankCodes (d : Domains) (drivers operands : IDs) (owner : Array (Option Nat)) :
    Option (Array IDs) := do
  let k := drivers.length
  let first ← operands.head?
  let some pivot := owner[first]! | none
  let mut codes := Array.replicate d.legal.size []
  for r in [:k-1] do
    let x ← unique (d.legal[pivot]!.filter fun x =>
      d.unary pivot x == 0 &&
      (d.legal[first]!.filter fun y => d.pair pivot first x y ≥ 0).length == r)
    codes := codes.modify pivot (· ++ [x])
  for i in drivers do
    if i != pivot then
      for x in (codes[pivot]!).take (k-1) do
        let y ← unique (d.legal[i]!.filter fun y => d.pair pivot i x y < 0)
        codes := codes.modify i (· ++ [y])
    let finals := d.legal[i]!.filter fun x => d.unary i x > 0
    guard (finals.length ≤ 1)
    codes := codes.modify i (· ++ finals)
    guard (codes[i]!.eraseDups.length == d.legal[i]!.length && codes[i]!.length == d.legal[i]!.length)
  for i in operands do
    let some dest := owner[i]! | none
    for rank in [:k-1] do
      let y ← unique (d.legal[i]!.filter fun y => drivers.any fun ref =>
        ref != dest && d.pair ref i (codes[ref]![rank]!) y > 0)
      codes := codes.modify i (· ++ [y])
    guard (codes[i]!.eraseDups.length == k-1)
    for x in d.legal[i]! do
      if !codes[i]!.contains x then
        guard (d.legal[dest]!.all fun y => d.pair i dest x y < 0)
  return codes

def addEdge (es : HashMap Nat (Nat × Nat)) (t : Int) (a b : Nat) :
    Option (HashMap Nat (Nat × Nat)) := do
  guard (t > 0 && !es.contains t.natAbs)
  return es.insert t.natAbs (a,b)

def classify (d : Domains) (labels : IDs) : Option (Array (Option Nat) × IDs × IDs) := do
  let n := d.legal.size
  let mut owner := Array.replicate n (none : Option Nat)
  let mut drivers := []
  let mut operands := []
  for i in labels do
    let mut forbidden := []
    for j in labels do
      if i == j then continue
      let mut blocked := false
      let mut switched := false
      for x in d.legal[i]! do
        for y in d.legal[j]! do
          let t := d.pair i j x y
          if t < 0 then blocked := true
          if t > 0 then switched := true
      if blocked && !switched then forbidden := j :: forbidden
    if let [j] := forbidden then
      owner := owner.set! i (some j)
      operands := i :: operands
    else drivers := i :: drivers
  return (owner,drivers,operands)

def checkPair (d : Domains) (codes : Array IDs) (owner : Array (Option Nat)) (k i j : Nat) :
    Option (Option Int × Bool) := do
  let distinct := owner[i]!.isNone && owner[j]!.isNone
  let before := owner[i]! == some j || owner[j]! == some i
  let tag := d.pair i j (codes[i]!.headD 0) (codes[j]!.headD 0)
  let edge := if distinct || before then none else some tag
  let mut blocked := false
  for (x,a) in codes[i]!.zipIdx do
    for (y,b) in codes[j]!.zipIdx do
      let expected : Int :=
        if before then
          if (if owner[i]! == some j then decide (a < b) else decide (a > b)) then 0 else -1
        else if a == b then (if distinct then -1 else tag) else 0
      let actual := d.pair i j x y
      if actual == expected then continue
      guard (actual == -1 && !before && owner[i]!.isNone != owner[j]!.isNone)
      let (p,q) := if owner[i]!.isSome then (a,b) else (b,a)
      guard (p == k-2 && q ≥ k-2)
      if q == p then blocked := true
  return (edge,blocked)

/-- Check every reachable unary and binary entry. A last-rank exception
may suppress one specific penultimate driver as an operand of the last. -/
def topology (d : Domains) (ext : Option Nat) : Option Topology := do
  let n := d.legal.size
  let labels := (List.range n).filter (fun i => some i != ext)
  let (owner,drivers,operands) ← classify d labels
  let k := drivers.length
  guard (k ≥ 3 && k ≤ 12 && !operands.isEmpty)
  for i in operands do guard (drivers.contains (owner[i]!.getD n))
  for j in drivers do guard ((operands.filter fun i => owner[i]! == some j).length ≤ 2)
  let codes ← rankCodes d drivers operands owner
  let mut edges : HashMap Nat (Nat × Nat) := {}
  let mut blocked := []
  for i in labels do
    for (r,x) in codes[i]!.zipIdx do
      let tag := d.unary i r
      if x == k-1 then edges ← addEdge edges tag i n
      else guard (tag == 0)
    for j in labels do
      if i ≥ j then continue
      let (tag,ban) ← checkPair d codes owner k i j
      if let some v := tag then edges ← addEdge edges v i j
      if ban then blocked := (if owner[i]!.isSome then (i,j) else (j,i)) :: blocked
  guard (edges.toList.any fun e => e.2.2 == n)
  let mut special := none
  if let some e := ext then
    let zeroCode ← unique (d.legal[e]!.filter fun x => d.unary e x > 0)
    let t := d.unary e zeroCode
    guard (!edges.contains t.natAbs)
    special := some t.natAbs
    for i in labels do
      for x in codes[i]! do guard (d.pair i e x zeroCode == 0)
    for y in d.legal[e]! do
      if y == zeroCode then continue
      -- Some rank must be occupied, yet no driver can occupy it together with y.
      guard ((List.range k).any fun r =>
        drivers.all fun j => (codes[j]![r]?).toList.all fun x => d.pair j e x y < 0)
  return ⟨drivers,owner,edges,special,blocked⟩

def infer (d : Domains) : Option Topology := do
  if let some t := topology d none then return t
  let widest := d.legal.foldl (fun w xs => max w xs.length) 0
  let e ← unique ((List.range d.legal.size).filter fun i => d.legal[i]!.length == widest)
  topology d (some e)
end Direct.Words
