-- SPDX-License-Identifier: MIT
import Direct.Search
import Lean.Data.HashMap
import Lean.Data.RBMap

/- Exact, bounded LRU component memoization. Each instance belongs to a
single normalized root, projection and price table. A hash collision
cannot substitute another component's count or compiled node. -/
namespace Direct.Cache

structure Key where
  bytes : ByteArray
  digest : UInt64
deriving Inhabited

instance : BEq Key where
  beq a b := a.digest == b.digest && a.bytes.data == b.bytes.data

instance : Hashable Key where
  hash a := a.digest

def key (b : ByteArray) : Key :=
  ⟨b, b.data.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211)
    (14695981039346656037 : UInt64)⟩

def Key.size (k : Key) := k.bytes.size

/-- Canonical unsigned base-128 coding. No fixed-width ID cutoff. -/
def put (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := out
  let mut k := n
  for _ in [:n.log2/7+1] do
    if k < 128 then return out.push k.toUInt8
    out := out.push (128+k%128).toUInt8
    k := k/128
  return out

def deltas (b : ByteArray) (xs : Array Nat) : ByteArray := Id.run do
  let mut out := put b xs.size
  let mut last := 0
  for x in xs do
    out := put out (x-last)
    last := x
  return out

private def less (a b : Array Nat) : Bool := Id.run do
  if a.size != b.size then return a.size < b.size
  for i in [:a.size] do
    if a[i]! != b[i]! then return a[i]! < b[i]!
  return false

def pack (rows : Search.Rows) : Key := Id.run do
  let coded := (rows.foldl Array.push #[]).map fun row =>
    ((row.foldl Array.push #[]).map (fun x => 2*x.natAbs + (decide (x < 0)).toNat)).qsort (· < ·)
  let mut out := put (ByteArray.empty.push 0) coded.size
  for row in coded.qsort less do out := deltas out row
  return key out

structure Entry where
  answer : Search.Counts
  stamp : Nat
  bytes : Nat
  node : Nat := 0

structure State where
  maxEntries : Nat := 100000
  maxBytes : Nat := 67108864
  table : Lean.HashMap Key Entry := {}
  ages : Lean.RBMap Nat Key compare := {}
  clock : Nat := 0
  bytes : Nat := 0
  hits : Nat := 0
  misses : Nat := 0
  evictions : Nat := 0

/-- Bound serialized keys, fixed entry overhead and the sizes of all
exact integer payloads. Allocator metadata is only an estimate. -/
def cost (k : Key) (a : Search.Counts) : Nat :=
  128 + k.size + (a.full.log2 + a.visible.log2 +
    a.mass.re.natAbs.log2 + a.mass.im.natAbs.log2 + 31)/8

def lookupKey (s : State) (k : Key) : Option Search.Counts × State := Id.run do
  let some e := s.table.find? k | return (none,{ s with misses := s.misses+1 })
  let stamp := s.clock+1
  let ages := (s.ages.erase e.stamp).insert stamp k
  let t := s.table.insert k { e with stamp }
  return (some e.answer,{ s with table := t, ages, clock := stamp, hits := s.hits+1 })

private def remove (s : State) (k : Key) (e : Entry) : State :=
  { s with table := s.table.erase k, ages := s.ages.erase e.stamp, bytes := s.bytes-e.bytes }

def insertKey (s : State) (k : Key) (answer : Search.Counts) (node : Nat := 0) :
    State := Id.run do
  let bytes := cost k answer
  let mut t := s
  if let some old := t.table.find? k then t := remove t k old
  if bytes > t.maxBytes || t.maxEntries == 0 then return t
  for _ in [:t.table.size] do
    if t.table.size < t.maxEntries && t.bytes+bytes ≤ t.maxBytes then break
    let some (_,old) := t.ages.min | return t
    let some e := t.table.find? old | return t
    t := { (remove t old e) with evictions := t.evictions+1 }
  let stamp := t.clock+1
  let entry : Entry := { answer, stamp, bytes, node }
  return { t with table := t.table.insert k entry, ages := t.ages.insert stamp k,
                  clock := stamp, bytes := t.bytes+bytes }

def lookup (s : State) (rows : Search.Rows) := lookupKey s (pack rows)

def insert (s : State) (rows : Search.Rows) (answer : Search.Counts) : State :=
  insertKey s (pack rows) answer

end Direct.Cache

