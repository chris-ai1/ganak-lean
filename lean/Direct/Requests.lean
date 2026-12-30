-- SPDX-License-Identifier: MIT
import Direct.Input
import Direct.Search

/- Conditional clause coverage, following coverage/obligations.hpp.
A row G ∨ S requests the same signed disjunction S whenever its local
guard G fails. Unlike an optional selector, a request adds no models.
Only the lifetime of a request occupies a bit on the frontier. -/
namespace Direct.Requests
open Lean Certify Search

abbrev Row := List Int
structure Split where
  blocks : Array Part
  crossing : Array Row
  owner : Array Nat
  free : List Nat

def divide (n : Nat) (rs : Rows) (cfg : Config) (width : Nat) : Option Split := do
  let short := rs.filter fun c => c.length < width
  let inc := incidence short
  let mut blocks := components cfg short.toArray inc
  let mut active := Array.replicate (n+1) false
  for c in rs do
    for x in c do active := active.set! x.natAbs true
  let mut free := []
  for v in [1:n+1] do
    if !active[v]! then free := v :: free
    else if !inc.contains v then blocks := blocks.push ⟨[],[v],v⟩
  guard (blocks.size ≥ 2 && blocks.all fun b => b.vars.length ≤ 64)
  blocks := blocks.qsort fun a b => a.vars.foldl min n < b.vars.foldl min n
  let mut owner := Array.replicate (n+1) blocks.size
  for j in [:blocks.size] do
    for v in blocks[j]!.vars do owner := owner.set! v j
  let mut crossing := #[]
  for c in rs do
    if c.length < width then continue
    let x :: _ := c | none
    let j := owner[x.natAbs]!
    if c.all (fun a => owner[a.natAbs]! == j) then
      blocks := blocks.modify j (fun b => { b with rows := c :: b.rows })
    else crossing := crossing.push (c.toArray.qsort (· < ·)).toList
  guard (!crossing.isEmpty)
  return ⟨blocks,crossing,owner,free⟩

structure Support where
  suppliers : Row
  guards : List (Nat × Row) := []
  mandatory : Bool := false
  first : Nat
  last : Nat
deriving Inhabited

/-- Try removing each local fragment and prefer a remainder repeated
in other rows. A heuristic choice only affects how many lanes are used.
Every selected factorization reconstructs the original row exactly. -/
def proposals (s : Split) (c : Row) : List (Row × Nat) := Id.run do
  let mut seen := []
  let mut out := [(c,s.blocks.size)]
  for x in c do
    let j := s.owner[x.natAbs]!
    if seen.contains j then continue
    seen := j :: seen
    out := ((c.filter fun y => s.owner[y.natAbs]! != j),j) :: out
  return out

def group (s : Split) : Array Support × Nat := Id.run do
  let mut freq : HashMap Row Nat := {}
  for c in s.crossing do
    for (r,_) in proposals s c do freq := freq.insert r (freq.getD r 0+1)
  let mut ids : HashMap Row Nat := {}
  let mut supports : Array Support := #[]
  let mut guards := 0
  for c in s.crossing do
    let mut best := (c,s.blocks.size)
    let mut score := freq.getD c 0
    for (r,j) in proposals s c do
      let f := freq.getD r 0
      if f > score || (f == score && f > 1 && r.length > best.1.length) then
        best := (r,j)
        score := f
    let (r,j) := best
    let id := ids.getD r supports.size
    if id == supports.size then
      ids := ids.insert r id
      let vs := r.map fun y => s.owner[y.natAbs]!
      supports := supports.push { suppliers := r, first := vs.foldl min s.blocks.size, last := vs.foldl max 0 }
    let b := supports[id]!
    if j == s.blocks.size then
      supports := supports.set! id { b with mandatory := true }
    else
      guards := guards+1
      let g := c.filter fun x => s.owner[x.natAbs]! == j
      supports := supports.set! id { b with guards := (j,g) :: b.guards, first := min b.first j, last := max b.last j }
  return (supports.qsort (fun a b => a.first < b.first),guards)

structure Fragment where
  yes : Nat := 0
  no : Nat := 0
deriving Inhabited

def fragment (bit : Array Nat) (row : Row) : Fragment := Id.run do
  let mut f : Fragment := {}
  for x in row do
    let b := bit[x.natAbs]!
    f := if x > 0 then { f with yes := f.yes ||| b } else { f with no := f.no ||| b }
  return f

def Fragment.hit (f : Fragment) (yes no : Nat) : Bool :=
  f.yes &&& yes != 0 || f.no &&& no != 0

structure Block where
  vars : Array Nat
  rows : List Fragment
  suppliers : List (Nat × Fragment) := []
  guards : List (Nat × Fragment) := []
  start : Nat := 0
  stop : Nat := 0
deriving Inhabited

structure Plan where
  blocks : Array Block
  supports : Nat
  conditional : Nat
  width : Nat
  free : List Nat

def compile (s : Split) (maxLanes := 64) : Option Plan := do
  let (ss,num) := group s
  let mut bits := Array.replicate s.owner.size 0
  let mut blocks : Array Block := #[]
  for b in s.blocks do
    let vs := b.vars.toArray
    for j in [:vs.size] do bits := bits.set! vs[j]! (2^j)
    blocks := blocks.push { vars := vs, rows := b.rows.map (fragment bits) }
  let mut ends := #[]
  for support in ss do
    let mut lane := 0
    for j in [:ends.size] do
      if ends[j]! < support.first then break
      lane := lane+1
    guard (lane < maxLanes)
    if lane == ends.size then ends := ends.push support.last
    else ends := ends.set! lane support.last
    let tag := 2^lane
    if support.mandatory then
      blocks := blocks.modify support.first fun b => { b with start := b.start ||| tag }
    blocks := blocks.modify support.last fun b => { b with stop := b.stop ||| tag }
    for (j,g) in support.guards do
      blocks := blocks.modify j fun b => { b with guards := (tag,fragment bits g) :: b.guards }
    for x in support.suppliers do
      blocks := blocks.modify s.owner[x.natAbs]! fun b => { b with suppliers := (tag,fragment bits [x]) :: b.suppliers }
  return ⟨blocks,ss.size,num,ends.size,s.free⟩

end Direct.Requests
