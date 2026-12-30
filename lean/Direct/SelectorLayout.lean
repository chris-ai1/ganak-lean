-- SPDX-License-Identifier: MIT
import Direct.Obligations

/- Optional supplier decoding. A selector s occurs once in a bridge
and otherwise only in clauses (!s or G). For fixed private values, s
can be true exactly when every attached G holds. Different occurrences
of !s may belong to independent private blocks. -/
namespace Direct.SelectorLayout
open Lean Certify Search Requests

structure Site where
  lit : Int
  id : Nat
  row : Nat
deriving Inhabited

structure System where
  links : Array (Array Site) := #[]
  sites : HashMap Nat Site := {}
  privateRows : Rows := []
  guards : Array (Site × Row) := #[]
  disabled : Nat := 0
deriving Inhabited

def frequencies (rs : Rows) : HashMap Int Nat := Id.run do
  let mut freq : HashMap Int Nat := {}
  for row in rs do
    for x in row do freq := freq.insert x (freq.getD x 0+1)
  return freq

def candidates (rs : Rows) (freq : HashMap Int Nat) (threshold width : Nat) :
    Option System := do
  let mut sites : HashMap Nat Site := {}
  let mut links := #[]
  let mut other := []
  for r in rs do
    if r.length < width || !r.all (fun x => freq.getD x 0 == 1 && freq.getD (-x) 0 ≥ threshold) then
      other := r :: other
      continue
    let mut group := #[]
    for x in r do
      guard (!sites.contains x.natAbs && sites.size < 4096)
      let s := Site.mk x sites.size links.size
      group := group.push s
      sites := sites.insert x.natAbs s
    links := links.push group
  guard (!links.isEmpty)
  let mut guards := #[]
  let mut privateRows := []
  let mut disabled := 0
  for r in other do
    let mut site := none
    let mut guardRow := []
    for x in r do
      if let some s := sites.get? x.natAbs then
        guard (x == -s.lit && site.isNone)
        site := some s
      else guardRow := x :: guardRow
    if let some s := site then
      if guardRow.isEmpty then disabled := disabled ||| 2^s.id
      else guards := guards.push (s,guardRow)
    else privateRows := r :: privateRows
  return ⟨links,sites,privateRows,guards,disabled⟩

structure Layer where
  block : Block
  finish : List (Array Site) := []
  erase : Nat := 0
deriving Inhabited

structure Plan where
  layers : Array Layer
  free : List Nat
  initial : Nat
  num : Nat
  links : Nat
deriving Inhabited

/-- Connect variables by private clauses and individual guards only.
Close each bridge once, on its last guard. An empty sentinel handles
bridges whose selectors are all disabled by unit clauses. -/
def plan (n : Nat) (cfg : Config) (sys : System) : Option Plan := do
  let allRows := sys.privateRows ++ sys.guards.toList.map Prod.snd
  let inc := incidence allRows
  let parts := components cfg allRows.toArray inc
  let mut layers : Array Layer := #[{ block := { vars := #[], rows := [] } }]
  let mut bits := Array.replicate (n+1) 0
  let mut owner := Array.replicate (n+1) 0
  for part in parts do
    let vs := part.vars.toArray
    guard (vs.size ≤ 64)
    for k in [:vs.size] do
      let v := vs[k]!
      guard (inProj cfg.shown v)
      bits := bits.set! v (2^k)
      owner := owner.set! v layers.size
    layers := layers.push { block := { vars := vs, rows := [] } }
  let mut free := []
  for v in [1:n+1] do
    if owner[v]! == 0 && !sys.sites.contains v then free := v :: free
  let mut ends := Array.replicate sys.links.size 0
  for r in sys.privateRows do
    let x :: _ := r | none
    let j := owner[x.natAbs]!
    guard (j > 0 && r.all fun y => owner[y.natAbs]! == j)
    let l := layers[j]!
    let b := l.block
    layers := layers.set! j { l with block := { b with rows := fragment bits r :: b.rows } }
  for (site,r) in sys.guards do
    let x :: _ := r | none
    let j := owner[x.natAbs]!
    guard (j > 0 && r.all fun y => owner[y.natAbs]! == j)
    let l := layers[j]!
    let b := l.block
    let gs := (2^site.id,fragment bits r) :: b.guards
    layers := layers.set! j { l with block := { b with guards := gs } }
    ends := ends.modify site.row (max j)
  for j in [:sys.links.size] do
    let row := sys.links[j]!
    let ids := row.foldl (fun m s => m ||| 2^s.id) 0
    layers := layers.modify ends[j]! fun l => { l with finish := row :: l.finish, erase := l.erase ||| ids }
  return ⟨layers,free,sys.disabled,sys.sites.size,sys.links.size⟩

end Direct.SelectorLayout
