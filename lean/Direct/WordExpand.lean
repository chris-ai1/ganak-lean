-- SPDX-License-Identifier: MIT
import Direct.WordLayout

/- Input normalization for ordered words. Ganak's control compiler
sometimes starts one step earlier, with a bank of ANDs instead of the
indicator CNF. Here a private single-use gate can reuse its own variable
for the replacement guard. Both extensions are unique for every satisfying
assignment to the remaining variables. -/
namespace Direct.Words
open Lean

def folded (rs : CNF) (ids : IDs) (v : Nat) : Option (Row × Row) := do
  guard (ids.length ≥ 4 && ids.length ≤ 258)
  let long := ids.filter (fun j => rs[j]!.length ≥ 3)
  let [i,j] := long | none
  let lit ← rs[i]!.find? (fun x => x.natAbs == v)
  guard (rs[j]!.contains lit)
  let mut terms := []
  for id in ids do
    if i == id || j == id then continue
    let row := rs[id]!
    guard (row.length == 2 && row.contains (-lit))
    terms := (-((row.erase (-lit)).headD 0)) :: terms
  let a := rs[i]!.erase lit
  let b := rs[j]!.erase lit
  let eq := fun (xs : Row) => xs.all (fun x => terms.contains x) && terms.all (fun x => xs.contains x)
  if eq a && b.length ≤ 5 then return (b,a)
  guard (eq b && a.length ≤ 5)
  return (a,b)

/-- Normalize an inverted indicator as well. This is a global change
of coordinates, used only for the unweighted full-model route. -/
def expand (n : Nat) (rs : CNF) : CNF := Id.run do
  let idx := indexRows n rs
  let mut removed := Array.replicate rs.size false
  let mut fresh : CNF := #[]
  let mut invert := Array.replicate (n+1) false
  for v in [1:n+1] do
    let ids := idx[v]!
    if ids.length < 4 || ids.length > 1024 then continue
    if ids.any (fun j => removed[j]!) then continue
    if let some (base,terms) := folded rs ids v then
      for j in ids do removed := removed.set! j true
      for x in base ++ terms do fresh := fresh.push [-x,v]
      fresh := fresh.push (-(v : Int) :: base)
    else
      let long := ids.filter fun j => rs[j]!.length > 2
      if let [j] := long then
        if rs[j]!.contains v && ids.all (fun k => j == k || rs[k]!.contains (-(v : Int))) then
          invert := invert.set! v true
  for j in [:rs.size] do
    if !removed[j]! then fresh := fresh.push rs[j]!
  return fresh.map (fun row => row.map fun x => if invert[x.natAbs]! then -x else x)
end Direct.Words
