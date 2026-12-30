-- SPDX-License-Identifier: MIT
import Direct.Cache

/- Row IDs refer to one immutable normalized root. Never reuse a cache
across roots, prices or projections. Restrictions and component splits
only remove original literals and rows, and never renumber them. -/
namespace Direct.Indexed

inductive Mode where
  | full
  | binary
  | intact
deriving BEq, Repr, Inhabited

structure Row where
  id : Nat
  original : Nat
  lits : List Int
deriving Inhabited

structure Problem where
  items : Array Row := #[]
deriving Inhabited

def Problem.rows (p : Problem) : Search.Rows := p.items.toList.map (·.lits)

def prepare (rows : Search.Rows) : Problem := Id.run do
  let mut items := #[]
  for r in rows do items := items.push (⟨items.size+1,r.length,r⟩ : Row)
  return ⟨items⟩

def restrict (p : Problem) (t : Search.Trail) : Problem := Id.run do
  let mut items := #[]
  for r in p.items do
    if let [ls] := Search.restrictRows [r.lits] t then items := items.push { r with lits := ls }
  return ⟨items⟩

structure Part where
  vars : List Nat
  problem : Problem
deriving Inhabited

def components (cfg : Search.Config) (p : Problem) (inc : Search.Incidence) :
    Array Part := Id.run do
  let ps := Search.components cfg (p.rows.foldl Array.push #[]) inc
  if ps.size == 1 then return #[⟨ps[0]!.vars,p⟩]
  let mut owner : Lean.HashMap Nat Nat := {}
  let mut blocks := #[]
  for q in ps do
    for v in q.vars do owner := owner.insert v blocks.size
    blocks := blocks.push (⟨q.vars,{}⟩ : Part)
  for r in p.items do
    let x::_ := r.lits | continue
    let some j := owner.find? x.natAbs | continue
    blocks := blocks.modify j fun q => { q with problem := ⟨q.problem.items.push r⟩ }
  return blocks

/-- An intact nonempty original row cannot disappear when all its
variables remain active in this component. Conversely all residual
literals of a surviving row are exactly its original literals in this
support. Shortened and empty rows are retained explicitly. -/
def key (p : Problem) (inc : Search.Incidence) (mode : Mode := .intact) : Cache.Key := Id.run do
  let tag : UInt8 := match mode with
    | .full => 1
    | .binary => 2
    | .intact => 3
  let vs := inc.fold (fun vs v _ => vs.push v) (#[] : Array Nat)
  let mut b := Cache.deltas (ByteArray.empty.push tag) (vs.qsort (· < ·))
  let mut last := 0
  for r in p.items do
    if !r.lits.isEmpty && r.lits.length == r.original &&
        (mode == .intact || (mode == .binary && r.original == 2)) then continue
    b := Cache.put b (r.id-last)
    last := r.id
  return Cache.key b

end Direct.Indexed

