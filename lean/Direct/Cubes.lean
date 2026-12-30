-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Partition a union of cubes into disjoint regions. Every split is on
a visible variable so witnesses in two leaves project to distinct models.
The same incremental trail and cache serve all terminal regions. -/
namespace Direct.Cubes
open Certify Incremental

abbrev Cube := List Int
abbrev Cover := List Cube

def shownPin (s : Session) (x : Int) : Bool :=
  x != 0 && x.natAbs < s.trail.db.values.size && inProj s.ctx.cfg.shown x.natAbs

def parse (s : Session) (tokens : List String) : Option Cover := do
  let mut out : Cover := []
  let mut pins : Cube := []
  for token in tokens do
    if token == "|" then
      out := pins.reverse :: out
      pins := []
    else
      let x ← token.toInt?
      guard (shownPin s x)
      pins := x :: pins
  return (pins.reverse :: out).reverse

/-- Drop impossible cubes, and erase all copies of satisfied pins. -/
def restrict (cs : Cover) (x : Int) : Cover :=
  cs.filterMap fun c =>
    if c.contains (-x) then none else some (c.filter (· != x))

def count (s : Session) (xs : Cover) (fuel : Nat) (outside := false) :
    Option (Answer × Session) := do
  guard (xs.all fun c => c.all (shownPin s))
  let mut tasks : List (Cube × Cover) := [([],xs)]
  let mut state := s
  let mut left := fuel
  let mut total : Answer := ⟨0,0,.zero,s.denominator⟩
  for _ in [:fuel+1] do
    let (pins,cs) :: rest := tasks |
      let stats := { state.book.stats with used := s.book.stats.used+(fuel-left) }
      let db := { state.trail.db with left }
      return (total,{ state with book := { state.book with stats },
                                 trail := { state.trail with db } })
    tasks := rest
    let cost := cs.foldl (fun k c => k+1+c.length) 1
    guard (cost ≤ left)
    left := left-cost
    let covered := cs.any List.isEmpty
    if !covered && !cs.isEmpty then
      let (x :: _) :: _ := cs | none
      tasks := (x :: pins,restrict cs x) :: ((-x) :: pins,restrict cs (-x)) :: tasks
    else if covered != outside then
      let (a,t) ← ask state pins left
      guard (a.denominator == total.denominator && t.trail.db.left ≤ left)
      state := t
      left := state.trail.db.left
      total := ⟨total.models+a.models,total.projections+a.projections,
                total.numerator+a.numerator,total.denominator⟩
  none

end Direct.Cubes
