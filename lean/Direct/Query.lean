-- SPDX-License-Identifier: MIT
import Direct.BDNNF

/- Projected queries on a compiled Decision-DNNF. The integer multiplicity
is independent of the exact Gaussian mass, even at cancellation points. -/
namespace Direct.Query
open Certify BDNNF

structure Value where
  n : Nat
  z : Gauss
instance : Inhabited Value := ⟨⟨0,.zero⟩⟩
def one : Value := ⟨1,.one⟩
def zero : Value := ⟨0,.zero⟩
instance : Add Value := ⟨fun a b => ⟨a.n+b.n,a.z+b.z⟩⟩
instance : Mul Value := ⟨fun a b => ⟨a.n*b.n,a.z*b.z⟩⟩

structure Conditions where
  shown : Option (Array Bool)
  weights : Option Weighting
  fixed : Array Int
  conflict : Bool
  denominator : Nat

def conditions (i : Input) (ls : List Int) : Option Conditions := do
  let shown := i.shown
  let mut fixed := Array.replicate (i.vars+1) (0 : Int)
  let mut conflict := false
  for x in ls do
    let v := x.natAbs
    guard (0 < v && v ≤ i.vars && inProj shown v)
    if fixed[v]! == -x then conflict := true
    fixed := fixed.set! v x
  let den := (i.weights.map fun w => w.total i.vars (inProj shown)).getD 1
  return ⟨shown,i.weights,fixed,conflict,den⟩

def Conditions.literal (c : Conditions) (x : Int) : Value :=
  if c.fixed[x.natAbs]! == -x then zero
  else if !inProj c.shown x.natAbs then one
  else match c.weights with
    | none => one
    | some w => ⟨1,w.weights x.natAbs (x > 0)⟩

def Conditions.factor (c : Conditions) : Value :=
  if c.conflict then zero else ⟨1,(c.weights.map (·.scale)).getD Gauss.one⟩

def Conditions.free (c : Conditions) (v : Nat) :=
  c.literal v + c.literal (-(v : Int))

def arcValue (c : Conditions) (ls : Array Int) (child : Value) :=
  ls.foldl (fun a l => a*c.literal l) child

def evaluate (g : BDNNF.Circuit) (c : Conditions) : Array Value := Id.run do
  let mut values := #[zero,one]
  for nd in g.nodes do
    let mut z := one
    match nd with
    | .conj kids units free =>
      for k in kids do z := z*values[k]!
      for l in units do z := z*c.literal l
      for v in free do z := z*c.free v
    | .choice arcs =>
      z := zero
      for (ls,k) in arcs do z := z + arcValue c ls values[k]!
    values := values.push z
  return values

def slot (x : Int) := 2*x.natAbs+(decide (x < 0)).toNat

structure Derivatives where
  nodes : Array Value
  lits : Array Value

/-- Send the outside product to each child and record the mass passing
through each literal. Prefix/suffix products avoid division by zero. -/
def reverseProduct (d : Derivatives) (c : Conditions) (values : Array Value)
    (parent : Value) (kids : Array Nat) (ls : Array Int) (free : Array Nat) :
    Derivatives := Id.run do
  let mut before := #[]
  let mut a := parent
  for k in kids do
    before := before.push a
    a := a*values[k]!
  for l in ls do
    before := before.push a
    a := a*c.literal l
  for v in free do
    before := before.push a
    a := a*c.free v
  let mut nodes := d.nodes
  let mut lits := d.lits
  let mut suffix := one
  for v in free.reverse do
    let others := before[before.size-1]! * suffix
    before := before.pop
    for x in [(v : Int),-(v : Int)] do
      lits := lits.modify (slot x) (· + others*c.literal x)
    suffix := suffix*c.free v
  for x in ls.reverse do
    suffix := suffix*c.literal x
    lits := lits.modify (slot x) (· + before[before.size-1]!*suffix)
    before := before.pop
  for k in kids.reverse do
    nodes := nodes.modify k (· + before[before.size-1]!*suffix)
    before := before.pop
    suffix := suffix*values[k]!
  return ⟨nodes,lits⟩

def marginal (g : BDNNF.Circuit) (c : Conditions) (values : Array Value) :
    Array Value := Id.run do
  let init := (Array.replicate values.size zero).set! g.root c.factor
  let mut d := (⟨init,Array.replicate (2*g.vars+2) zero⟩ : Derivatives)
  for j in [:g.nodes.size] do
    let k := g.nodes.size-1-j
    let outer := d.nodes[k+2]!
    match g.nodes[k]! with
    | .conj kids ls free => d := reverseProduct d c values outer kids ls free
    | .choice arcs =>
      for (ls,child) in arcs do d := reverseProduct d c values outer #[child] ls #[]
  return d.lits

/-- Mixed-radix random access. The count used for indexing is always
unweighted and counts only the surviving assignments. -/
def model (g : BDNNF.Circuit) (c : Conditions) (values : Array Value)
    (index : Nat) : Option (Array Int) := do
  guard (!c.conflict && index < values[g.root]!.n)
  let mut out := Array.replicate (g.vars+1) (0 : Int)
  let mut work := [(g.root,index)]
  for _ in [:g.nodes.size+g.vars+2] do
    let (id,rank)::tail := work | break
    work := tail
    if id == 1 then continue
    guard (id ≥ 2)
    let mut r := rank
    match g.nodes[id-2]! with
    | .conj kids units free =>
      for l in units do out := out.set! l.natAbs l
      for v in free do
        let radix := (c.free v).n
        guard (radix > 0)
        let x := if c.fixed[v]! != 0 then c.fixed[v]! else
          if r%2 == 0 then -(v : Int) else (v : Int)
        out := out.set! v x
        r := r/radix
      for k in kids do
        let size := values[k]!.n
        guard (size > 0)
        work := (k,r%size)::work
        r := r/size
      guard (r == 0)
    | .choice arcs =>
      let mut found := false
      for (ls,k) in arcs do
        let size := (arcValue c ls values[k]!).n
        if r < size then
          for x in ls do out := out.set! x.natAbs x
          work := (k,r)::work
          found := true
          break
        r := r-size
      guard found
  guard work.isEmpty
  for v in [1:g.vars+1] do guard (out[v]! != 0)
  return out

end Direct.Query

