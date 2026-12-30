-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Unique
open Lean Certify Search

structure Column where
  visible : Bool := false
  hi : Gauss := .one
  lo : Gauss := .one
deriving Inhabited

structure Tables where
  mask : Nat
  off : Nat
  on : Nat
  cols : List (Nat × Nat)
  visible : Nat

/-- Visible variables occupy the low bits so projection can fold
hidden assignment pairs by repeated halving. -/
def tables (v : Nat) (cs : Array Column) (rows : Array (List Int))
    (ids : List Nat) : Option Tables := do
  let mut visible := #[]
  let mut hidden := #[]
  let mut known : HashMap Nat Unit := {}
  for j in ids do
    for x in rows[j]! do
      let w := x.natAbs
      if w == v || known.contains w then continue
      guard (known.size < 10)
      known := known.insert w ()
      if cs[w]!.visible then visible := visible.push w else hidden := hidden.push w
  let vars := visible ++ hidden
  let mask := 2^(2^vars.size)-1
  let mut bits : HashMap Nat Nat := {}
  let mut cols := []
  for k in [:vars.size] do
    let x := vars[k]!
    let b := mask ^^^ (mask / (2^(2^k)+1))
    bits := bits.insert x b
    cols := (x,b) :: cols
  let mut off := mask
  let mut on := mask
  for j in ids do
    let mut sat := 0
    let mut pos := false
    let mut neg := false
    for x in rows[j]! do
      if x.natAbs == v then
        if x > 0 then pos := true else neg := true
      else
        let a := bits.getD x.natAbs 0
        sat := sat ||| (if x > 0 then a else mask ^^^ a)
    if !pos then on := on &&& sat
    if !neg then off := off &&& sat
  return ⟨mask,off,on,cols,visible.size⟩

def project (t : Tables) (bits : Nat) : Nat := Id.run do
  let mut out := bits
  for k in [:t.cols.length-t.visible] do
    let width := 2^(t.cols.length-1-k)
    out := (out &&& (2^width-1)) ||| (out >>> width)
  return out

inductive Kind where
  | impossible
  | fixed (value : Bool)
  | alias (lit : Int)
  | free
  | unique
deriving Repr, BEq

def classify (t : Tables) (a : Column) : Option Kind := do
  if t.off == 0 && t.on == 0 then return .impossible
  if t.off == 0 then return .fixed true
  if t.on == 0 then return .fixed false
  if t.off == t.on then return .free
  guard (t.off &&& t.on == 0)
  let support := t.off ||| t.on
  for (v,c) in t.cols do
    if t.on == support &&& c then return .alias (v : Int)
    if t.off == support &&& c then return .alias (-(v : Int))
  guard (a.hi == a.lo)
  if a.visible then guard (project t t.on &&& project t t.off == 0)
  return .unique

def merge (a b : List Int) : Option (List Int) := do
  let mut r := a
  for x in b do
    guard (!r.contains (-x))
    if !r.contains x then r := x :: r
  return r

def put (out : Rows) (r : List Int) : Rows :=
  if out.any (fun c => c.all r.contains) then out
  else r :: out.filter (fun c => !r.all c.contains)

def residual (pivot : Int) (kind : Kind) (rows : Array (List Int))
    (ids : List Nat) : Option Rows := do
  let mut pos := []
  let mut neg := []
  let mut out := []
  let mut size := 0
  for j in ids do
    let c := rows[j]!
    size := size + c.length
    if c.contains pivot then pos := c.erase pivot :: pos
    else
      guard (c.contains (-pivot))
      neg := c.erase (-pivot) :: neg
  match kind with
  | .impossible => return [[]]
  | .fixed true => return neg
  | .fixed false | .free => return pos
  | .alias x =>
    for c in pos do
      if let some d := merge c [x] then out := put out d
    for c in neg do
      if let some d := merge c [-x] then out := put out d
  | .unique =>
    guard (pos.length*neg.length ≤ 128)
    for a in pos do
      for b in neg do
        if let some d := merge a b then out := put out d
  guard (out.length ≤ ids.length && volume out ≤ size + ids.length + 1)
  return out

structure Result where
  rows : Rows
  cols : Array Column
  defined : HashMap Nat Unit
  left : Nat
  pivots : Nat := 0
  free : Nat := 0
  fixed : Nat := 0
  aliases : Nat := 0
  unique : Nat := 0

def account (s : Result) (v : Nat) (kind : Kind) : Result := Id.run do
  let a := s.cols[v]!
  if kind == .free then return { s with pivots := s.pivots+1, free := s.free+1 }
  let out := { s with pivots := s.pivots+1, defined := s.defined.insert v () }
  match kind with
  | .impossible => return out
  | .fixed value =>
    let z := if value then a.hi else a.lo
    let cols := out.cols.set! v { a with hi := z, lo := z }
    return { out with cols, fixed := out.fixed+1 }
  | .alias x =>
    let b := out.cols[x.natAbs]!
    let hi := b.hi * (if x > 0 then a.hi else a.lo)
    let lo := b.lo * (if x > 0 then a.lo else a.hi)
    let b' : Column := ⟨a.visible || b.visible,hi,lo⟩
    let cols := (out.cols.set! x.natAbs b').set! v {}
    return { out with cols, aliases := out.aliases+1 }
  | _ => return { out with unique := out.unique+1 }

def pass (s : Result) : Result := Id.run do
  let base := 8*volume s.rows
  if base > s.left/2 then return s
  let rows := (s.rows.foldl Array.push #[])
  let widths := rows.map List.length
  let mut gone := Array.replicate rows.size false
  let mut added := #[]
  let mut out := { s with left := s.left-base }
  for (v,ids) in (incidence s.rows).toList do
    if ids.length > 64 || ids.any (fun j => gone[j]! || widths[j]! > 11) then continue
    if ids.length == 1 && widths[ids.head!]! > 1 then continue
    let cost := 176*ids.length
    if cost > out.left/2 then continue
    out := { out with left := out.left-cost }
    let some t := tables v out.cols rows ids | continue
    let some kind := classify t out.cols[v]! | continue
    if kind == .impossible then return { out with rows := [[]] }
    let extra := 100 * min 128 (ids.length*ids.length)
    if extra > out.left/2 then continue
    out := { out with left := out.left-extra }
    let some rs := residual v kind rows ids | continue
    out := account out v kind
    for j in ids do gone := gone.set! j true
    for r in rs do added := added.push r
  if out.pivots == s.pivots then return out
  for j in [:rows.size] do
    if !gone[j]! then added := added.push rows[j]!
  return { out with rows := added.toList }

def run (s : Result) : Result := Id.run do
  let mut out := s
  for _ in [:8] do
    if out.rows.isEmpty || out.rows == [[]] then break
    let next := pass out
    if next.pivots == out.pivots then return next
    out := next
  return out

end Direct.Unique
