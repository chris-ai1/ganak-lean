-- SPDX-License-Identifier: MIT
import Direct.BDNNF

/- A reader for the canonical, uncompressed decision-DNNF profile
written by Direct.BDNNF. Check structure before exposing query operations.
This checks the diagram itself, not equivalence to any source formula. -/
namespace Direct.Read
open Certify

def field (b : ByteArray) (i : Nat) : Option (String × Nat) := do
  let (k,j) ← (number b i).toOption
  guard (j+k ≤ b.size)
  let s ← String.fromUTF8? (b.extract j (j+k))
  return (s,j+k)

def header (b : ByteArray) : Option Input := do
  guard (isCircuit b && (u32 b 8).toOption == some 2)
  let (n,i) ← (number b 16).toOption
  guard (n ≤ 2000000)
  let (k,j) ← (number b i).toOption
  guard (k == 1 || k == 2)
  let ("producer",j) ← field b j | none
  let ("ganak-lean",j) ← field b j | none
  if k == 1 then return ⟨n,[],none,none⟩
  let ("projection",j) ← field b j | none
  let (s,_) ← field b j
  let mut vs := #[]
  let mut prev := 0
  for token in words s do
    guard (token.utf8ByteSize ≤ 7)
    let v ← token.toNat?
    guard (prev < v && v ≤ n)
    prev := v
    vs := vs.push v
  return ⟨n,[],some vs.toList,none⟩

/-- Enforce the decoded table budget before allocating it. A canonical
stream contains one or more node frames followed by a footer, or just
the footer for a constant. Check declared sizes against the input. -/
def frames (b : ByteArray) (n : Nat) : Option Nat := do
  let mut pos := 16 + (← (u32 b 12).toOption)
  let mut total := 0
  for _ in [:b.size/24+1] do
    let kind ← (u32 b pos).toOption
    let count ← (u32 b (pos+4)).toOption
    let size ← (u32 b (pos+8)).toOption
    let stop := pos+20+size
    guard (stop+4 ≤ b.size && (u32 b (pos+12)).toOption == some size)
    guard ((u32 b stop).toOption == some size)
    let sum ← (u32 b (pos+16)).toOption
    guard (BDNNF.crc (b.extract (pos+20) stop) == sum)
    if kind == 2 then
      guard (count == 0 && stop+20 == b.size)
      return total
    guard (kind == 1 && count > 0 && 2*count ≤ size)
    total := total+count
    guard (total ≤ 2000000 && (total+2)*n ≤ 536870912)
    pos := stop+4
  none

/-- Coordinates from a gap-coded field arrive in ascending order.
Combine blocks relative to their first bit in a balanced tree, so a long
free set does not reallocate the full variable universe per literal. -/
private def mask (vs : Array Nat) : Nat := Id.run do
  if vs.isEmpty then return 0
  let mut start := vs[0]!-1
  let mut bits := 0
  let mut blocks := #[]
  for v in vs do
    if v-1 ≥ start+64 then
      blocks := blocks.push (start,bits)
      start := v-1
      bits := 0
    bits := bits ||| (1 <<< (v-1-start))
  blocks := blocks.push (start,bits)
  for _ in [:blocks.size.log2+1] do
    if blocks.size == 1 then break
    let mut next := #[]
    for k in [:(blocks.size+1)/2] do
      let (x,a) := blocks[2*k]!
      if let some (y,b) := blocks[2*k+1]? then
        next := next.push (x,a ||| (b <<< (y-x)))
      else next := next.push (x,a)
    blocks := next
  let (first,value) := blocks[0]!
  return value <<< first

structure Part where
  kids : Array Nat := #[]
  units : Array Int := #[]
  free : Array Nat := #[]
  scope : Nat := 0
  count : Nat := 1

def part (n : Nat) (shown : Option (Array Bool)) (info : Array (Nat × Nat))
    (arc : Certify.Arc) : Option Part := do
  let mut p : Part := {}
  for item in arc do
    match item with
    | .node j =>
      let (scope,count) ← info[j+2]?
      guard (p.scope &&& scope == 0)
      p := { p with
        kids := p.kids.push (j+2)
        scope := p.scope ||| scope
        count := p.count*count }
    | .lit l =>
      let v := l.var
      guard (v > 0 && v ≤ n && (p.units.back?.getD 0).natAbs < v)
      let x : Int := if l.pos then v else -(v:Int)
      p := { p with units := p.units.push x }
    | .free v =>
      guard (v ≤ n && v > p.free.back?.getD 0 && inProj shown v)
      p := { p with free := p.free.push v }
  let fixed := mask (p.units.map Int.natAbs)
  let loose := mask p.free
  guard (fixed &&& loose == 0 && p.scope &&& (fixed ||| loose) == 0)
  return { p with scope := p.scope ||| fixed ||| loose, count := p.count <<< p.free.size }

def read (b : ByteArray) : Option (Input × BDNNF.Circuit) := do
  guard (b.size ≤ 67108864)
  let i ← header b
  let shown := i.shown
  let records ← frames b i.vars
  let (ns,root,defs) ← (parseCircuit b).toOption
  guard (defs == 0 && ns.size == records)
  let mut info : Array (Nat × Nat) := #[(0,0),(0,1)]
  let mut nodes := #[]
  let mut used := Array.replicate (ns.size+2) false
  for arcs in ns do
    match arcs with
    | [a] =>
      let p ← part i.vars shown info a
      guard (p.scope != 0)
      for k in p.kids do used := used.set! k true
      nodes := nodes.push (.conj p.kids p.units p.free)
      info := info.push (p.scope,p.count)
    | [a,b] =>
      let x ← part i.vars shown info a
      let y ← part i.vars shown info b
      guard (x.scope == y.scope && x.free.isEmpty && y.free.isEmpty)
      guard (x.kids.size ≤ 1 && y.kids.size ≤ 1 && x.units.size == 1 && y.units.size == 1)
      guard (x.units[0]! == -y.units[0]! && inProj shown x.units[0]!.natAbs)
      let k := x.kids.getD 0 1
      let j := y.kids.getD 0 1
      used := (used.set! k true).set! j true
      nodes := nodes.push (.choice #[(x.units,k),(y.units,j)])
      info := info.push (x.scope,x.count+y.count)
    | _ => none
  let (scope,count) ← info[root]?
  guard (root == 0 || scope == (1 <<< i.vars)-1)
  for j in [2:info.size] do guard (j == root || used[j]!)
  let g : BDNNF.Circuit := ⟨i.vars,i.proj,nodes,root,count⟩
  -- Byte agreement also checks frame checksums, directory, footer,
  -- canonical varints, metadata and absence of trailing data.
  let canon ← BDNNF.encode g
  guard (canon.data == b.data)
  return (i,g)

end Direct.Read

