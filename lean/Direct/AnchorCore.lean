-- SPDX-License-Identifier: MIT
import Direct.Relations

/- Recover signed incidence and the product of a row graph with a label set.
Every proposed product is checked against all the covers and exclusions. -/
namespace Direct.Anchor
open Lean Certify Search

abbrev Vec := Array Nat
abbrev Matrix := Array Vec

structure Work where
  left : Nat
  branches : Nat := 0
  splits : Nat := 0
  peakTerms : Nat := 0
  peakStates : Nat := 0
  factors : HashMap Vec Nat := {}
  orbits : Nat := 0
  layouts : Nat := 0
deriving Inhabited

abbrev M := StateT Work Option
-- A failed representation consumes work even when trying another seed.
abbrev Trial := OptionT M

def pay (n : Nat) : M Unit := do
  let w ← get
  guard (n ≤ w.left)
  set {w with left := w.left-n}

def full (n : Nat) : Nat := 2^n-1

def pop (n : Nat) : Nat := Id.run do
  let mut x := n
  let mut k := 0
  for _ in [:n.log2+1] do
    if x == 0 then break
    x := x &&& (x-1)
    k := k+1
  return k

def fact (n : Nat) := (Array.range n).foldl (fun x i => x*(i+1)) 1

structure Graph where
  adj : Matrix
  edges : Vec
deriving Inhabited

def Graph.empty (n : Nat) : Graph := ⟨Array.replicate n #[],Array.replicate n 0⟩
def Graph.edge (g : Graph) (a b : Nat) := g.edges[a]!.testBit b

def Graph.connect (g : Graph) (a b : Nat) : Graph :=
  if g.edge a b then g else
  ⟨(g.adj.modify a (·.push b)).modify b (·.push a),
   (g.edges.modify a (· ||| 2^b)).modify b (· ||| 2^a)⟩

structure Problem extends Graph where
  q : Nat
  eligible : Vec
  pins : Vec
  exact : Bool
  kind : String
deriving Inhabited

def Problem.m (p : Problem) := p.adj.size

structure Raw extends Graph where
  covers : Matrix
  units : Array (Option Bool)
deriving Inhabited

def idx (x : Int) := x.natAbs-1

/-- Two literals in any non-unit clause need the same polarity after
reorientation. Solve these parity conditions component by component,
preferring long covers to unit covers and frequent conflicts. -/
def orient (n : Nat) (rs : Rows) : M (Array Bool) := do
  let mut links : Array (List (Nat × Bool)) := Array.replicate n []
  let mut freq := Array.replicate (2*n) 0
  let mut seeds := #[]
  let mut units := #[]
  for c in rs do
    let x::xs := c | failure
    guard (xs.length < 64)
    if xs.isEmpty then units := units.push x
    if xs.length > 1 then seeds := seeds.push x
    for y in c do
      let k := 2*idx y + if y < 0 then 1 else 0
      freq := freq.modify k (·+1)
      if y == x then continue
      let same := decide (x > 0) == decide (y > 0)
      links := links.modify (idx x) ((idx y,same) :: ·)
      links := links.modify (idx y) ((idx x,same) :: ·)
  seeds := seeds ++ units
  for k in [:2*n] do
    if freq[k]! > 1 then
      let x : Int := Int.ofNat (k/2+1)
      seeds := seeds.push (if k%2 == 0 then -x else x)
  for v in [:n] do seeds := seeds.push (Int.ofNat (v+1))
  let mut signs := Array.replicate n false
  let mut seen := Array.replicate n false
  for x in seeds do
    if seen[idx x]! then continue
    let mut queue := #[idx x]
    seen := seen.set! (idx x) true
    signs := signs.set! (idx x) (decide (x > 0))
    for j in [:n] do
      if j ≥ queue.size then break
      let v := queue[j]!
      for (u,same) in links[v]! do
        let pos := signs[v]! == same
        if seen[u]! then guard (signs[u]! == pos)
        else
          signs := signs.set! u pos
          seen := seen.set! u true
          queue := queue.push u
  return signs

def incidence (n : Nat) (rs : Rows) : M (Option Raw) := do
  let signs ← orient n rs
  let mut g := Graph.empty n
  let mut unit : Array (Option Bool) := Array.replicate n none
  let mut known : HashMap Vec Unit := {}
  let mut cs := #[]
  let mut covered := Array.replicate n false
  for c in rs do
    let x::xs := c | failure
    let v := idx x
    let pos := signs[v]! == decide (x > 0)
    if xs.isEmpty then
      if unit[v]! == some (!pos) then return none
      unit := unit.set! v (some pos)
    else if pos then
      let row := (c.toArray.map idx).qsort (· < ·)
      if known.contains row then continue
      known := known.insert row ()
      cs := cs.push row
      for u in row do covered := covered.set! u true
    else
      let [y] := xs | failure
      g := g.connect v (idx y)
  for v in [:n] do
    if unit[v]! == some true && !covered[v]! then
      cs := cs.push #[v]
      unit := unit.set! v none
  guard (!cs.isEmpty)
  return some ⟨g,cs,unit⟩

def pin (raw : Raw) (p : Problem) (i a v : Nat) : Problem := Id.run do
  let some val := raw.units[v]! | return p
  let allowed := if val then 2^a else full p.q ^^^ 2^a
  return {p with eligible := p.eligible.modify i (· &&& allowed), pins := p.pins.push i}

end Direct.Anchor
