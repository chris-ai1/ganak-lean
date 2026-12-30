-- SPDX-License-Identifier: MIT
import Direct.WordOrder

namespace Direct.Words
open Lean
/-- a = signed b, where b = 0 denotes false. -/
structure Link where
  a : Nat
  b : Nat
  flip : Bool
  deriving Inhabited, Repr

def parity (rs : CNF) (ids : IDs) (v : Nat) : Option Link := do
  guard (ids.length ≥ 4 && ids.length ≤ 64)
  let mut mask := 0
  let mut args := []
  for j in ids do
    let row := rs[j]!
    guard (row.length == 3)
    let pair := ((row.map Int.natAbs).erase v).toArray.qsort (· < ·)
    if args.isEmpty then args := pair.toList
    guard (pair.toList == args)
    let mut p := 0
    for x in row do
      if x < 0 then p := p ||| (if x.natAbs == v then 4 else if x.natAbs == pair[0]! then 2 else 1)
    mask := mask ||| (1 <<< p)
  guard (mask == 0x96 || mask == 0x69)
  return ⟨args[0]!,args[1]!,mask == 0x69⟩

structure Wires where
  ports : Array Row
  aliases : List Link
  rows : CNF
  width : Nat
  deriving Inhabited

abbrev Links := HashMap Nat (List Link)
def unpack (n : Nat) (c : Cut) (t : Topology) : Option (Links × CNF) := do
  let idx := indexRows n c.dataRows
  let mut removed := Array.replicate c.dataRows.size false
  let mut privateBits := Array.replicate (n+1) false
  let mut ls : Links := {}
  for g in c.switches do
    guard (t.edges.contains g.id || t.special == some g.id)
    let mut links := []
    for z in g.tails do
      let v := z.natAbs
      if let some l := parity c.dataRows idx[v]! v then
        for id in idx[v]! do removed := removed.set! id true
        privateBits := privateBits.set! v true
        links := {l with flip := l.flip != decide (z < 0)} :: links
      else links := ⟨v,0,decide (z < 0)⟩ :: links
    ls := ls.insert g.id links
  guard (ls.size == t.edges.size + t.special.toList.length)
  for (_,links) in ls.toList do
    for l in links do guard (!privateBits[l.a]! && !privateBits[l.b]!)
  let mut rs := #[]
  for j in [:c.dataRows.size] do
    if !removed[j]! then rs := rs.push c.dataRows[j]!
  return (ls,rs)

def toggle (xs : IDs) (v : Nat) := if xs.contains v then xs.erase v else v :: xs

/-- Propose one or two word ports per physical variable. Shared copies
have the symmetric difference of their two incidence signatures. -/
def roles (n : Nat) (t : Topology) (ls : Links) : Option (Array IDs) := do
  let mut incident := Array.replicate (t.result+1) []
  let mut sig := Array.replicate (n+1) []
  for (tag,(i,j)) in t.edges.toList do
    incident := incident.modify i (tag :: ·)
    incident := incident.modify j (tag :: ·)
    for l in ls.getD tag [] do
      sig := sig.modify l.a (toggle · tag)
      if l.b != 0 then sig := sig.modify l.b (toggle · tag)
  let mut dict : HashMap IDs IDs := {}
  for i in [:incident.size] do
    if incident[i]!.isEmpty then continue
    for j in [i:incident.size] do
      if incident[j]!.isEmpty then continue
      let key := if i == j then incident[i]! else incident[j]!.foldl toggle incident[i]!
      let key := (key.toArray.qsort (· < ·)).toList
      if !dict.contains key || i == j then
        dict := dict.insert key (if i == j then [i] else [i,j])
  let mut role := Array.replicate (n+1) []
  for x in [1:n+1] do
    if !sig[x]!.isEmpty then
      let group ← dict.get? ((sig[x]!).toArray.qsort (· < ·)).toList
      role := role.set! x group
  return role

abbrev Slots := HashMap (Nat × Nat) Nat
def signed (v : Nat) (flip : Bool) : Int := if flip then -(v : Int) else v

def orient (i j : Nat) (a b : Nat) (role : Array IDs) : Option (Nat × Nat) := do
  if role[a]!.contains i && (b == 0 || role[b]!.contains j) then return (i,j)
  guard (role[a]!.contains j && (b == 0 || role[b]!.contains i))
  return (j,i)

def slotGraph (t : Topology) (ls : Links) (role : Array IDs) :
    Option (Array (Nat × Nat) × CNF) := do
  let mut slots : Slots := {}
  let mut labels := #[(0,0)]
  for x in [1:role.size] do
    for i in role[x]! do
      slots := slots.insert (i,x) labels.size
      labels := labels.push (i,x)
  let mut adj : Array Row := Array.replicate labels.size []
  for (tag,(i,j)) in t.edges.toList do
    for l in ls.getD tag [] do
      if l.b == 0 then continue
      let (u,v) ← orient i j l.a l.b role
      let a ← slots.get? (u,l.a)
      let b ← slots.get? (v,l.b)
      adj := adj.modify a (signed b l.flip :: ·)
      adj := adj.modify b (signed a l.flip :: ·)
  return (labels,adj)

def lanes (adj : CNF) : Option (Array Int × Nat) := do
  let mut lane := Array.replicate adj.size (0 : Int)
  let mut width : Nat := 0
  for s in [1:adj.size] do
    if lane[s]! != 0 then continue
    width := width+1
    guard (width ≤ 256)
    lane := lane.set! s width
    let mut todo := #[s]
    for k in [:adj.size] do
      if k ≥ todo.size then break
      let a := todo[k]!
      for y in adj[a]! do
        let b := y.natAbs
        let want := if y < 0 then -lane[a]! else lane[a]!
        if lane[b]! == 0 then
          todo := todo.push b
          lane := lane.set! b want
        else guard (lane[b]! == want)
  guard (width > 0)
  return (lane,width)

def validate (t : Topology) (ls : Links) (role : Array IDs) (tags : Array Int)
    (width : Nat) (ports : Array (Array Int)) : Option (Array Row) := do
  let mut names := ports
  let mut missing := []
  for (tag,(i,j)) in t.edges.toList do
    let mut seen := Array.replicate width false
    for l in ls.getD tag [] do
      let (u,v) ← orient i j l.a l.b role
      let k := tags[l.a]!.natAbs-1
      guard (!seen[k]!)
      seen := seen.set! k true
      let x := names[u]![k]!
      let y := names[v]![k]!
      guard (x.natAbs == l.a)
      if l.b != 0 then
        guard (y.natAbs == l.b && (decide (x < 0) != decide (y < 0)) == l.flip)
      else
        let fixed := signed role.size (decide (x < 0) == l.flip)
        guard (y == 0 || y == fixed)
        names := names.modify v (·.set! k fixed)
    for k in [:width] do
      if !seen[k]! then missing := (i,j,k) :: missing
  for (i,j,k) in missing do guard (names[i]![k]! == names[j]![k]!)
  for i in t.drivers ++ t.drivers.flatMap t.args ++ [t.result] do
    guard (!(names[i]!.contains 0))
  return names.map Array.toList

/-- Follow parity edges between distinct copies to assign lane numbers
and orientations. Distinct slots of a shared variable may differ in sign. -/
def align (t : Topology) (ls : Links) (role : Array IDs) :
    Option (Array Int × Array Row) := do
  let (labels,adj) ← slotGraph t ls role
  let (lane,width) ← lanes adj
  let mut names := Array.replicate (t.result+1) (Array.replicate width (0 : Int))
  let mut tags := Array.replicate role.size (0 : Int)
  for s in [1:labels.size] do
    let (i,x) := labels[s]!
    let bit := lane[s]!.natAbs
    guard (tags[x]! == 0 || tags[x]!.natAbs == bit)
    tags := tags.set! x bit
    guard (names[i]![bit-1]! == 0)
    names := names.modify i (·.set! (bit-1) (signed x (lane[s]! < 0)))
  return (tags,← validate t ls role tags width names)

def wiring (n : Nat) (c : Cut) (t : Topology) : Option Wires := do
  let (ls,rs) ← unpack n c t
  let role ← roles n t ls
  let (_,ports) ← align t ls role
  let width := ports[t.result]!.length
  let mut aliases := []
  if let some tag := t.special then
    aliases := ls.getD tag []
    guard (aliases.length == width)
    let mut used := Array.replicate (n+1) false
    for l in aliases do
      guard (l.b != 0)
      for x in [l.a,l.b] do
        guard (role[x]!.isEmpty && !used[x]!)
        used := used.set! x true
  return ⟨ports,aliases,rs,width⟩
end Direct.Words
