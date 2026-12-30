-- SPDX-License-Identifier: MIT
import Direct.Elimination

/- Mixed-radix sum/product elimination. Table IDs identify exact cell
vectors within a single run. The same join can occur on different
variables, so the cache records the local wiring and all radices. -/
namespace Direct.Join
open Lean Certify Search

structure Factor where
  scope : Array Nat
  id : Nat
deriving Inhabited

abbrev Wiring := Array (Nat × Array Nat)
abbrev Key := Array Nat × Wiring

structure Store where
  left : Nat
  data : Array (Array Nat) := #[]
  ids : HashMap (Array Nat) Nat := {}
  joins : HashMap Key Nat := {}
  cells : Nat := 0
  words : Nat := 0
  hits : Nat := 0
  shared : Nat := 0
  peak : Nat := 0
  width : Nat := 0
  cacheCost : Nat := 0
deriving Inhabited

abbrev M := StateT Store Option

def charge (cost : Nat) : M Unit := do
  let s ← get
  guard (cost ≤ s.left)
  set { s with left := s.left-cost }

def intern (a : Array Nat) : M Nat := do
  let words := a.foldl (fun n x => n+1+x.log2/64) 0
  charge (words+1)
  let s ← get
  if let some id := s.ids.get? a then
    set { s with shared := s.shared+1 }
    return id
  let id := s.data.size
  guard (id < 250000 && s.cells+a.size ≤ 2000000 && s.words+words ≤ 8000000)
  set { s with ids := s.ids.insert a id, data := s.data.push a,
               cells := s.cells+a.size, words := s.words+words }
  return id

def place (rank : Array Nat) (bs : Array (List Factor)) (f : Factor) :=
  let first := f.scope.foldl (fun j v => min j rank[v]!) bs.size
  bs.modify first (f :: ·)

/-- Encode the assignment number in a factor's original axis order.
The eliminated coordinate varies fastest in the outer enumeration. -/
def offset (radix stride axes : Array Nat) (m : Nat) : Nat := Id.run do
  let mut index := 0
  for j in axes.reverse do
    index := index * radix[j]! + (m / stride[j]!) % radix[j]!
  return index

def compute (r : Array Nat) (w : Wiring) : M Nat := do
  let mut stride := #[]
  let mut size := 1
  for k in r do
    guard (k > 0)
    stride := stride.push size
    size := size*k
    guard (size ≤ 4000000)
  let work := w.foldl (fun n e => n+1+e.2.size) 1
  guard (size/r[0]! ≤ 262144)
  charge (work*size)
  let data := (← get).data
  let mut cells := #[]
  for q in [:size/r[0]!] do
    let mut total := 0
    for b in [:r[0]!] do
      let mut amount := 1
      for (id,axes) in w do
        let j := offset r stride axes (q*r[0]!+b)
        amount := amount*data[id]![j]!
        if amount == 0 then break
      total := total+amount
    cells := cells.push total
  modify fun s => { s with peak := max s.peak cells.size }
  intern cells

def contract (dims rank : Array Nat) (v : Nat) (bucket : List Factor) : M Factor := do
  let mut rest := #[]
  for f in bucket do
    charge (1+f.scope.size*32)
    guard (f.scope.contains v)
    for x in f.scope do
      if x != v && !rest.contains x then rest := rest.push x
      guard (rest.size ≤ 32)
  rest := rest.qsort (fun x y => rank[x]! < rank[y]!)
  let vars := #[v] ++ rest
  let r := vars.map fun x => dims[x]!
  let mut wires : Wiring := #[]
  for f in bucket do
    let mut axes := #[]
    for x in f.scope do
      let some pos := vars.finIdxOf? x | failure
      axes := axes.push pos.val
    wires := wires.push (f.id,axes)
  -- A different permutation of equal IDs may miss a cache hit but
  -- cannot alias distinct joins. Repeated inputs remain in the key.
  let w := wires.qsort fun a b => a.1 < b.1
  let key := (r,w)
  modify fun s => { s with width := max s.width rest.size }
  if let some id := (← get).joins.get? key then
    modify fun s => { s with hits := s.hits+1 }
    return ⟨rest,id⟩
  let id ← compute r w
  let cost := w.foldl (fun n e => n+2+e.2.size) (r.size+2)
  if (← get).cacheCost+cost ≤ 500000 then
    modify fun s => { s with joins := s.joins.insert key id, cacheCost := s.cacheCost+cost }
  return ⟨rest,id⟩

def evaluate (dims rank seq : Array Nat) (factors : Array Factor) : M Nat := do
  let mut buckets := Array.replicate seq.size ([] : List Factor)
  for f in factors do buckets := place rank buckets f
  let mut scalar := 1
  for k in [:seq.size] do
    let v := seq[k]!
    let bucket := buckets[k]!
    buckets := buckets.set! k []
    if bucket.isEmpty then
      scalar := scalar*dims[v]!
      continue
    let f ← contract dims rank v bucket
    if f.scope.isEmpty then
      scalar := scalar*(← get).data[f.id]![0]!
      if scalar == 0 then return 0
    else
      guard (k < rank[f.scope[0]!]!)
      buckets := place rank buckets f
  return scalar

def describe (s : Store) :=
  s!"tables {s.data.size} reused {s.shared} joinHits {s.hits} width {s.width} peakCells {s.peak} storedCells {s.cells}"

def boolean (n : Nat) (rank seq : Array Nat) (rs : Rows) : M Nat := do
  let mut factors := #[]
  for (scope,bad) in (Tables.groupRows rank rs).toList do
    let size := 2^scope.length
    charge size
    let mut a := Array.replicate size 1
    for j in bad do a := a.set! j 0
    let id ← intern a
    factors := factors.push (Factor.mk scope.toArray id)
  evaluate (Array.replicate (n+1) 2) rank seq factors

def measure (i : Input) (fuel : Nat) : Option (Answer × String × Nat) := do
  let cost := 1+i.vars+inputWork i
  guard (i.vars ≤ 200000 && cost < fuel && i.weights.isNone && i.cnf.length ≤ 500000)
  let mask := i.shown
  for v in [1:i.vars+1] do guard (inProj mask v)
  let rs ← normalize i
  if rs.any List.isEmpty then return (⟨0,0,.zero,1⟩,"emptyClause 1",cost)
  guard (rs.all fun c => c.length ≤ 18)
  let plan ← Order.eliminate i.vars rs (fuel-cost)
  let (rank,seq) ← Tables.sequence i ⟨none,none⟩ plan
  let (z,s) ← (boolean i.vars rank seq rs).run { left := plan.left }
  return (⟨z,z,⟨z,0⟩,1⟩,describe s ++ s!" used {fuel-s.left}",fuel-s.left)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let (a,t,_) ← measure i fuel
  return (a,t)

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.Join
