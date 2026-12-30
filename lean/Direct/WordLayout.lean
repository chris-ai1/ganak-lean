-- SPDX-License-Identifier: MIT
import Direct.Circuit

/- Recover rank domains and guarded word equalities. Adapted from
direct_count/control/word_layout.hpp and word_compact.hpp. A grouping
proposal is never used without checking the actual control truth tables. -/
namespace Direct.Words
open Lean Certify Search
abbrev Row := List Int
abbrev IDs := List Nat
abbrev Index := Array (List Nat)
abbrev CNF := Array Row

def indexRows (n : Nat) (rs : CNF) : Index := Id.run do
  let mut idx := Array.replicate (n+1) []
  for j in [:rs.size] do
    for x in rs[j]! do idx := idx.modify x.natAbs (j :: ·)
  return idx

/-- Components after removing the designated vertices. -/
def roots (rs : CNF) (idx : Index) (skip : Array Bool) : Array Nat := Id.run do
  let mut root := Array.replicate idx.size 0
  let mut seen := Array.replicate rs.size false
  for x in [1:idx.size] do
    if skip[x]! || root[x]! != 0 then continue
    root := root.set! x x
    let mut todo := #[x]
    for j in [:idx.size] do
      if j ≥ todo.size then break
      for id in idx[todo[j]!]! do
        if seen[id]! then continue
        seen := seen.set! id true
        for l in rs[id]! do
          let y := l.natAbs
          if !skip[y]! && root[y]! == 0 then
            todo := todo.push y
            root := root.set! y x
  return root

structure Switch where
  id : Nat
  base : Row
  tails : Row
  deriving Inhabited, Repr

/-- Find t ↔ OR(base) together with at least one extra implication
t ∨ ¬z. Only those extra implications cross the control/data cut. -/
def switches (n : Nat) (rs : CNF) (idx : Index) : Option (List Switch × CNF) := do
  let mut out := []
  let mut removed := Array.replicate rs.size false
  for v in [1:n+1] do
    if idx[v]!.length < 4 || idx[v]!.length > 1024 then continue
    let mut base : Row := []
    let mut bins := []
    let mut ok := true
    for j in idx[v]! do
      let row := rs[j]!
      if row.contains (-(v : Int)) && base.isEmpty && row.length ≥ 3 && row.length ≤ 6 then
        base := row.erase (-(v : Int))
      else if row.length == 2 && row.contains (v : Int) then
        bins := (j,-((row.erase (v : Int)).headD 0)) :: bins
      else
        ok := false
        break
    if !ok || base.isEmpty || !base.all (fun x => bins.any (·.2 == x)) then continue
    let tails := bins.filter (fun b => !base.contains b.2)
    if tails.isEmpty then continue
    for (j,_) in tails do
      guard (!removed[j]!)
      removed := removed.set! j true
    out := ⟨v,base,(tails.map Prod.snd).eraseDups⟩ :: out
  guard (out.length ≥ 3 && out.length ≤ 512)
  let mut kept := #[]
  for j in [:rs.size] do
    if !removed[j]! then kept := kept.push rs[j]!
  return (out,kept)

structure Cut where
  bits : Array IDs
  switches : List Switch
  control : CNF
  dataRows : CNF
  free : Nat
  deriving Inhabited

def separate (n : Nat) (rows : CNF) : Option Cut := do
  let allIdx := indexRows n rows
  let (gs,rs) ← switches n rows allIdx
  let idx := indexRows n rs
  let root := roots rs idx (Array.replicate (n+1) false)
  let mut control := Array.replicate (n+1) false
  for g in gs do control := control.set! root[g.id]! true
  let mut signatures := Array.replicate (n+1) []
  let mut direct := []
  for g in gs do
    guard (g.tails.all fun l => !control[root[l.natAbs]!]!)
    let mut scope := []
    for l in g.base do
      let v := l.natAbs
      if idx[v]!.length > 8 then break
      let ts := (idx[v]!).filter (fun j => rs[j]!.length == 3)
      if ts.length != 4 then break
      let pair := ((rs[ts.headD 0]!).map Int.natAbs).erase v
      scope := pair ++ scope
    if scope.length == g.base.length * 2 && scope.length ≥ 6 then
      for x in scope.eraseDups do signatures := signatures.modify x (g.id :: ·)
    else direct := (g.base.map Int.natAbs) :: direct
  let mut byScope : HashMap IDs IDs := {}
  let mut free := 0
  for x in [1:n+1] do
    if allIdx[x]!.isEmpty then free := free+1
    let s := signatures[x]!
    if s.length ≥ 2 then byScope := byScope.insert s (x :: byScope.getD s [])
  let mut bits : Array IDs := #[]
  let mut marked := Array.replicate (n+1) false
  for (_,vs) in byScope.toList do
    if vs.length < 3 || vs.length > 5 then continue
    for x in vs do marked := marked.set! x true
    bits := bits.push vs
  for vs in direct do
    if vs.length < 3 || vs.length > 5 || vs.any (fun x => marked[x]!) then continue
    for x in vs do marked := marked.set! x true
    bits := bits.push vs
  guard (bits.size ≥ 4 && bits.size ≤ 32)
  for g in gs do guard (!marked[g.id]!)
  let mut ctl := #[]
  let mut data := #[]
  for row in rs do
    if control[root[(row.headD 0).natAbs]!]! then ctl := ctl.push row
    else data := data.push row
  return ⟨bits,gs,ctl,data,free⟩

/-- A nonnegative entry names the unique enabled switch, or zero when
none is enabled. A negative entry is an impossible point. -/
abbrev Tables := HashMap IDs (Array Int)
structure Domains where
  tables : Tables
  legal : Array IDs
  widths : Array Nat
  deriving Inhabited

def Domains.unary (d : Domains) (i x : Nat) : Int :=
  ((d.tables.getD [i] #[])[x]?).getD 0

def Domains.pair (d : Domains) (i j x y : Nat) : Int :=
  let (a,b,u,v) := if i < j then (i,j,x,y) else (j,i,y,x)
  ((d.tables.getD [a,b] #[])[u+v*d.widths[a]!]?).getD 0

def tables (n : Nat) (c : Cut) (fuel : Nat) : Option (Domains × Nat) := do
  let mut label := Array.replicate (n+1) c.bits.size
  for i in [:c.bits.size] do
    for x in c.bits[i]! do label := label.set! x i
  let idx := indexRows n c.control
  let root := roots c.control idx (label.map (· != c.bits.size))
  let mut support := Array.replicate (n+1) []
  for row in c.control do
    let r := row.foldl (fun u l => max u root[l.natAbs]!) 0
    if r != 0 then
      for l in row do
        let k := label[l.natAbs]!
        if k < c.bits.size && !support[r]!.contains k then
          support := support.modify r (k :: ·)
          guard (support[r]!.length ≤ 2)
  let mut groups : HashMap IDs Rows := {}
  for row in c.control do
    let r := row.foldl (fun u l => max u root[l.natAbs]!) 0
    let ks := if r == 0 then (row.map fun l => label[l.natAbs]!).eraseDups else support[r]!
    guard (ks.length ≤ 2 && !ks.isEmpty)
    let key := (ks.toArray.qsort (· < ·)).toList
    groups := groups.insert key (row :: groups.getD key [])
  let mut indicators := Array.replicate (n+1) false
  for g in c.switches do indicators := indicators.set! g.id true
  let widths := c.bits.map (fun xs => 2^xs.length)
  let mut legal := Array.replicate c.bits.size []
  let mut ts : Tables := {}
  let mut left := fuel
  for size in [1:3] do
    for (ks,rows) in groups.toList do
      if ks.length != size then continue
      let vs := ks.flatMap fun k => c.bits[k]!
      let nodes := ((rows.flatMap (List.map Int.natAbs)).filter (fun x => root[x]! != 0)).eraseDups
      let points := 2^vs.length
      guard (points ≤ left && nodes.length ≤ 128)
      left := left-points
      let mut t : Array Int := Array.replicate points (-1)
      for p in [:points] do
        if let [a,b] := ks then
          if !legal[a]!.contains (p%widths[a]!) || !legal[b]!.contains (p/widths[a]!) then continue
        let mut pins : Trail := {}
        let mut bit := 0
        for x in vs do
          pins := pins.insert x (p.testBit bit)
          bit := bit+1
        let cost := volume rows
        guard (left ≥ cost)
        let (res,e) ← propagate (restrictRows rows pins) nodes { fuel := left-cost }
        left := e.fuel
        let some (remains,fixed) := res | continue
        guard (remains.isEmpty && fixed.size == nodes.length)
        let mut active := 0
        for x in nodes do
          if indicators[x]! && fixed.get? x == some false then
            guard (active == 0)
            active := x
        t := t.set! p active
        if let [i] := ks then legal := legal.modify i (p :: ·)
      ts := ts.insert ks t
  guard (legal.all fun xs => !xs.isEmpty)
  return (⟨ts,legal,widths⟩,left)
end Direct.Words
