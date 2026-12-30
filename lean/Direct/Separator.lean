-- SPDX-License-Identifier: MIT
import Direct.Search
import Direct.Input
import Direct.Inline

/- Counting through small clause separators. Each block exposes two different
histograms. Full assignments supply one exact boundary mask each. A visible
assignment supplies a whole family of masks, one per possible hidden witness,
and its price appears only once. -/
namespace Direct.Separator
open Lean Certify Search

def maxCuts := 4
def maxWidth := 18
def maxTrials := 96

structure Tree where
  vars : List Nat := []
  edges : List Nat := []
deriving Inhabited

structure Split where
  cuts : List Nat
  owner : Array Nat
  trials : Nat
  left : Nat

/-- If a merge exceeds the width, the edges of the two trees plus this
clause connect too many variables. Every valid cut must hit this list.
The owners are maintained directly since both trees have bounded size. -/
def attempt (n width : Nat) (rows : Array (List Int)) (cuts : List Nat) :
    Except (List Nat) (Array Nat) := do
  let mut owner := Array.range (n+1)
  let mut trees := owner.map (fun v => (⟨[v],[]⟩ : Tree))
  for j in [:rows.size] do
    if cuts.contains j then continue
    let x :: xs := rows[j]! | continue
    let mut a := owner[x.natAbs]!
    for y in xs do
      let mut b := owner[y.natAbs]!
      if a == b then continue
      if trees[a]!.vars.length < trees[b]!.vars.length then
        let t := a
        a := b
        b := t
      let edges := j :: (trees[b]!.edges ++ trees[a]!.edges)
      if edges.length ≥ width then
        throw ((edges.eraseDups.toArray.qsort (· > ·)).toList)
      for v in trees[b]!.vars do owner := owner.set! v a
      trees := trees.set! a ⟨trees[b]!.vars ++ trees[a]!.vars,edges⟩
  return owner

def partition (n width : Nat) (rows : Array (List Int)) (fuel : Nat) : Option Split := do
  guard (0 < width && width ≤ maxWidth)
  let mut forced := []
  let mut price := n+1
  for j in [:rows.size] do
    let len := rows[j]!.length
    price := price+1+len
    if len > width then forced := j :: forced
  guard (forced.length ≤ maxCuts)
  let mut pending := [forced]
  let mut left := fuel
  for trial in [:maxTrials] do
    let cuts :: tail := pending | none
    guard (price ≤ left)
    left := left-price
    pending := tail
    match attempt n width rows cuts with
    | .ok owner => return ⟨cuts,owner,trial+1,left⟩
    | .error choices =>
      if cuts.length < maxCuts then
        pending := choices.map (· :: cuts) ++ pending
  none

structure Fragment where
  pos : Nat := 0
  neg : Nat := 0
deriving Inhabited

def Fragment.put (f : Fragment) (x : Int) (bit : Nat) : Fragment :=
  if x > 0 then { f with pos := f.pos ||| bit } else { f with neg := f.neg ||| bit }

def Fragment.hit (f : Fragment) (bits : Nat) : Bool :=
  (bits &&& f.pos) != 0 || (bits &&& f.neg) != f.neg

structure Block where
  vars : Array Nat := #[]
  hidden : Nat := 0
  tests : List Fragment := []
  boundary : Array Fragment := #[]
deriving Inhabited

def blocks (cfg : Config) (rows : Array (List Int)) (s : Split) : Array Block := Id.run do
  let mut out : Array Block := Array.replicate s.owner.size {boundary := Array.replicate s.cuts.length {}}
  let mut bit := Array.replicate s.owner.size 0
  for shown in [false,true] do
    for v in [1:s.owner.size] do
      if inProj cfg.shown v != shown then continue
      let j := s.owner[v]!
      let b := out[j]!
      bit := bit.set! v (2^b.vars.size)
      out := out.set! j {b with vars := b.vars.push v, hidden := b.hidden + if shown then 0 else 1}
  for j in [:rows.size] do
    let c := rows[j]!
    let k := ((s.cuts.toArray.finIdxOf? j).map Fin.val).getD s.cuts.length
    if k < s.cuts.length then
      for x in c do
        let v := x.natAbs
        out := out.modify s.owner[v]! fun b =>
          { b with boundary := b.boundary.modify k (fun f => f.put x bit[v]!) }
    else
      let t := c.foldl (fun (f : Fragment) x => f.put x bit[x.natAbs]!) {}
      out := out.modify s.owner[(c.headD 0).natAbs]! (fun b => {b with tests := t :: b.tests})
  return out.filter (fun b => !b.vars.isEmpty)

/-- Canonical antichain. A smaller achievable set of hits cannot help
when a larger one is available for the same visible assignment. -/
abbrev Family := List Nat

def addMask (f : Family) (m : Nat) : Family :=
  if f.any (fun z => z ||| m == z) then f else
  ((m :: f.filter (fun z => z ||| m != m)).toArray.qsort (· < ·)).toList

def join (f g : Family) : Family :=
  f.foldl (fun acc x => g.foldl (fun a y => addMask a (x ||| y)) acc) []

structure Hist where
  full : HashMap Nat Nat := {}
  images : HashMap Family Counts := {}

def Hist.add (h : Hist) (f : Family) (a : Counts) : Hist :=
  {h with images := h.images.insert f (branches true (h.images.getD f zero) a)}

def histogram (cfg : Config) (b : Block) : Hist := Id.run do
  let mut hist : Hist := {}
  for visible in [:2^(b.vars.size-b.hidden)] do
    let mut f := []
    for witness in [:2^b.hidden] do
      let bits := (visible <<< b.hidden) ||| witness
      if !b.tests.all (fun c => c.hit bits) then continue
      let mut mask := 0
      for j in [:b.boundary.size] do
        if b.boundary[j]!.hit bits then mask := mask + 2^j
      hist := {hist with full := hist.full.insert mask (1+hist.full.getD mask 0)}
      f := addMask f mask
    if f.isEmpty then continue
    let mut w := Gauss.one
    if let some prices := cfg.weights then
      for k in [b.hidden:b.vars.size] do
        w := w * prices.weights b.vars[k]! (visible.testBit (k-b.hidden))
    hist := hist.add f ⟨0,1,w⟩
  return hist

def combine (a b : Hist) : Hist := Id.run do
  let mut h : Hist := {}
  for (x,n) in a.full.toList do
    for (y,m) in b.full.toList do
      let k := x ||| y
      h := {h with full := h.full.insert k (h.full.getD k 0 + n*m)}
  for (x,n) in a.images.toList do
    for (y,m) in b.images.toList do
      h := h.add (join x y) (product n m)
  return h

def solve (i : Input) (fuel width : Nat) : Option (Answer × String) := do
  guard (i.vars ≤ 8192 && i.cnf.length ≤ 65536 && i.vars < fuel)
  guard ((i.proj.getD []).all (fun v => 0 < v && v ≤ i.vars))
  let raw := inputWork i
  let setup := 8*(raw+i.vars+1)
  guard (setup ≤ fuel && raw ≤ 2000000)
  let rs ← normalize i
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let den := (i.weights.map (fun w => w.total i.vars (inProj cfg.shown))).getD 1
  guard (den > 0)
  if rs.any List.isEmpty then return (⟨0,0,.zero,den⟩,"separator empty clause")
  let mut seen : HashMap (List Int) Unit := {}
  let mut cs := #[]
  for c in rs do
    let key := (c.toArray.qsort (· < ·)).toList
    if seen.contains key then continue
    seen := seen.insert key ()
    cs := cs.push key
  let rows := cs.qsort (fun a b => a.length < b.length)
  let s ← partition i.vars width rows (fuel-setup)
  let bs := blocks cfg rows s
  let k := s.cuts.length
  let mut left := s.left
  let mut h : Hist := {full := ({} : HashMap Nat Nat).insert 0 1}
  h := h.add [0] ⟨0,1,.one⟩
  let mut peak := 1
  let mut largest := 0
  for b in bs do
    largest := max largest b.vars.size
    let cost := 2^b.vars.size * (1+b.tests.length+k) +
      (if i.weights.isSome then 2^(b.vars.size-b.hidden)*(b.vars.size-b.hidden) else 0)
    guard (cost ≤ left)
    left := left-cost
    let hist := histogram cfg b
    let work := hist.full.size*h.full.size + hist.images.size*h.images.size*(1+k*k)
    guard (work ≤ left)
    left := left-work
    h := combine h hist
    peak := max peak h.images.size
    if h.full.isEmpty then break
  let target := 2^k-1
  let z := h.images.getD [target] zero
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  let ans := (⟨h.full.getD target 0,z.visible,scale*z.mass,den⟩ : Answer)
  return (ans,s!"separator cuts={k} blocks={bs.size} width={largest} trials={s.trials} families={peak} work={fuel-left}")

/-- Some long cut clauses have been encoded as binary trees of OR
definitions. On a failed direct partition, inline certified one-use
gates and retry on the smaller projection with its adjusted prices. -/
def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.vars ≤ 8192 && i.cnf.length ≤ 65536 && i.vars < fuel)
  let reserve := if i.vars > maxWidth then fuel/4 else 0
  if let some result := solve i (fuel-reserve) maxWidth then return result
  let p ← Inline.prepare i reserve
  let (a,t) ← solve p.input p.left maxWidth
  return (a,t ++ s!" inlined={p.removed} rounds={p.rounds}")

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst

end Direct.Separator
