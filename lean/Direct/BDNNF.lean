-- SPDX-License-Identifier: MIT
import Certify.Parse

namespace Direct.BDNNF
open Certify

inductive Node where
  | conj (kids : Array Nat) (units : Array Int) (free : Array Nat)
  | choice (arcs : Array (Array Int × Nat))
deriving Inhabited, Repr

structure Circuit where
  vars : Nat
  projection : Option (List Nat)
  nodes : Array Node
  root : Nat
  count : Nat
deriving Inhabited, Repr

def putNat (data : ByteArray) (k : Nat) : ByteArray := Id.run do
  let mut out := data
  let mut n := k
  for _ in [:k.log2/7+1] do
    if n < 128 then return out.push n.toUInt8
    out := out.push (128+n%128).toUInt8
    n := n/128
  return out

def little (data : ByteArray) (k n : Nat) : ByteArray := Id.run do
  let mut out := data
  for i in [:n] do out := out.push (k >>> (8*i)).toUInt8
  return out

def atom (data : ByteArray) (s : String) : ByteArray :=
  putNat data s.utf8ByteSize ++ s.toUTF8

def field (b : ByteArray) (k v : String) := atom (atom b k) v

def crcTable : Array UInt32 := (Array.range 256).map fun i => Id.run do
  let mut x : UInt32 := i.toUInt32
  for _ in [:8] do
    x := if x &&& 1 == 1 then (x >>> (1 : UInt32)) ^^^ 0x82f63b78 else x >>> (1 : UInt32)
  return x

def crc (bytes : ByteArray) : Nat :=
  let v := bytes.data.foldl (fun (x : UInt32) b =>
    (x >>> (8 : UInt32)) ^^^ crcTable[((x ^^^ b.toUInt32) &&& 255).toNat]!) 0xffffffff
  (~~~v).toNat

def frame (out : ByteArray) (kind count : Nat) (data : ByteArray) : ByteArray :=
  let b := little (little out kind 4) count 4
  let b := little (little b data.size 4) data.size 4
  little (little b (crc data) 4 ++ data) data.size 4

def gaps (data : ByteArray) (ids : Array Nat) : ByteArray := Id.run do
  let mut b := putNat data ids.size
  let mut prev := 0
  for v in ids.qsort (· < ·) do
    b := putNat b (v-prev)
    prev := v+1
  return b

def literals (data : ByteArray) (ls : Array Int) : ByteArray :=
  gaps data (ls.map fun l => 2*l.natAbs + (decide (l < 0)).toNat)

def refId (self child : Nat) := if child < 2 then child else self+1-child

def record (data : ByteArray) (id : Nat) (node : Node) : ByteArray × Nat × Nat := Id.run do
  match node with
  | .conj kids units free =>
    let tag := (if units.isEmpty then 0 else 4) + (if free.isEmpty then 0 else 8)
    let mut b := putNat (data.push tag.toUInt8) kids.size
    for k in kids do b := putNat b (refId id k)
    if !units.isEmpty then b := literals b units
    if !free.isEmpty then b := gaps b free
    return (b,kids.size,units.size+free.size)
  | .choice arcs =>
    let mut b := putNat (data.push 1) arcs.size
    let mut count := 0
    for (ls,k) in arcs do
      b := putNat (literals b ls) (refId id k)
      count := count+ls.size
    return (b,arcs.size,count)

/-- Format very large exact counts by splitting at powers of 10^18.
Each final block fits in a machine word. Only the leading block may drop
zero digits. This leaves the canonical decimal wire format unchanged. -/
def decimal (n : Nat) : String := Id.run do
  let mut base := 1000000000000000000
  if n < base then return toString n
  let mut divisors := #[]
  for _ in [:n.log2.log2+1] do
    if n < base then break
    divisors := divisors.push base
    base := base*base
  let mut blocks := #[n]
  for d in divisors.reverse do
    let mut next := #[]
    for b in blocks do
      let q := b / d
      if q != 0 || !next.isEmpty then next := next.push q
      next := next.push (b-q*d)
    blocks := next
  let mut out := ""
  for b in blocks do
    let s := toString b
    if !out.isEmpty then
      for _ in [:18-s.utf8ByteSize] do out := out.push '0'
    out := out ++ s
  return out

def encode (c : Circuit) (blockSize := 65536) : Option ByteArray := do
  let header := putNat (putNat ByteArray.empty c.vars) (if c.projection.isSome then 2 else 1)
  let mut header := field header "producer" "ganak-lean"
  if let some visible := c.projection then
    header := field header "projection" (String.intercalate " " (visible.map toString))
  let mut out := little (little circuitMagic 2 4) header.size 4 ++ header
  let mut payload := ByteArray.empty
  let mut sizes := #[]
  let mut edges := 0
  let mut lits := 0
  let mut num := 0
  for j in [:c.nodes.size] do
    let (b,e,l) := record payload (j+2) c.nodes[j]!
    payload := b
    edges := edges+e
    lits := lits+l
    num := num+1
    if payload.size ≥ blockSize || j+1 == c.nodes.size then
      guard (payload.size < 2^32 && num < 2^32)
      out := frame out 1 num payload
      sizes := sizes.push (payload.size+24,num)
      payload := ByteArray.empty
      num := 0
  let offset := out.size
  let mut footer := [c.nodes.size,edges,lits,c.root,sizes.size].foldl putNat ByteArray.empty
  for (size,k) in sizes do footer := putNat (putNat footer size) k
  footer := putNat (putNat footer 0) 2
  footer := field footer "props" "DECOMPOSABLE DETERMINISTIC SMOOTH CLEAN"
  footer := field footer "count" (decimal c.count)
  guard (footer.size < 2^32)
  out := frame out 2 0 footer
  return little out offset 8 ++ "BDNNFEND".toUTF8

end Direct.BDNNF

