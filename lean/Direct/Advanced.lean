-- SPDX-License-Identifier: MIT
import Direct.Preprocess

namespace Direct.Advanced
open Lean Search

abbrev Graph := HashMap Int (List (Int × Nat))
abbrev Known := HashMap (Int × Int) Unit

def key (a b : Int) : Int × Int := if a < b then (a,b) else (b,a)

def graph (cs : Array (List Int)) : Graph := Id.run do
  let mut g : Graph := {}
  for j in [:cs.size] do
    let [a,b] := cs[j]! | continue
    g := g.insert (-a) ((b,j) :: g.findD (-a) [])
    g := g.insert (-b) ((a,j) :: g.findD (-b) [])
  return g

def reach (g : Graph) (x : Int) (removed : Array Bool) (skip budget : Nat) :
    HashMap Int Unit × Nat := Id.run do
  let mut seen : HashMap Int Unit := {}
  seen := seen.insert x ()
  let mut q := #[x]
  let mut used := 0
  for k in [:budget] do
    if k == q.size then break
    for (y,j) in g.findD q[k]! [] do
      if used ≥ budget then return (seen,used)
      used := used+1
      if j == skip || removed.getD j false || seen.contains y then continue
      seen := seen.insert y ()
      q := q.push y
  return (seen,used)

/-- Bounded resolution on short antecedents. Keep only clauses of
width at most two, and reject tautological resolvents. -/
def resolve (rows : Rows) (budget : Nat) : Rows × Nat := Id.run do
  let mut index : HashMap Int Rows := {}
  let mut known : Known := {}
  let mut extra := #[]
  let mut used := 0
  for c in rows do
    if let [a,b] := c then known := known.insert (key a b) ()
  for c in rows do
    if c.length > 3 then continue
    for x in c do
      let tail := c.erase x
      for other in index.findD (-x) [] do
        if used+8 > budget || extra.size ≥ 2048 then return (extra.toList,used)
        used := used+8
        if other.any (fun y => tail.contains (-y)) then continue
        let r := tail ++ other.filter (fun y => !tail.contains y)
        if r.isEmpty then return ([[]],used)
        if r.length > 2 then continue
        let a := r.head!
        let b := r.getLast!
        if a == -b || known.contains (key a b) then continue
        known := known.insert (key a b) ()
        extra := extra.push r
      index := index.insert x (tail :: index.findD x [])
  return (extra.toList,used)

def hyper (rows : Rows) (budget : Nat) : Rows × Nat := Id.run do
  let cs := rows.foldl Array.push #[]
  let g := graph cs
  let mut index : HashMap Int Rows := {}
  let mut known : Known := {}
  let mut added := #[]
  let mut used := 0
  for c in rows do
    if let [a,b] := c then known := known.insert (key a b) ()
    if c.length ≥ 3 && c.length ≤ 12 then
      for a in c do index := index.insert (-a) (c :: index.findD (-a) [])
  for (x,_) in g.toList do
    if used ≥ budget || added.size ≥ 2048 then break
    let (seen,cost) := reach g x #[] cs.size (min 512 (budget-used))
    used := used + cost
    for (a,_) in seen.toList do
      for c in index.findD a [] do
        if used+c.length > budget || added.size ≥ 2048 then return (added.toList,used)
        used := used+c.length
        let r := c.filter (fun y => !seen.contains (-y))
        let y := match r with
          | [] => -x
          | [v] => v
          | _ => x
        if y == x || seen.contains y || known.contains (key (-x) y) then continue
        known := known.insert (key (-x) y) ()
        added := added.push (if y == -x then [-x] else [-x,y])
  return (added.toList,used)

/-- Remove transitive binary clauses sequentially. Every alternate
path must avoid both the candidate and all previously deleted clauses.
For a longer clause, x → y makes x redundant in (x ∨ y ∨ ...). -/
def reduce (p : Preprocess.Result) (limit : Nat) : Preprocess.Result := Id.run do
  let cs := p.rows.foldl Array.push #[]
  let g := graph cs
  let mut removed := mkArray cs.size false
  let mut used := p.used
  let mut stats := p.stats
  let mut out := #[]
  let cutoff := used + (limit-used)/2
  for i in [:cs.size] do
    if used ≥ cutoff then break
    let [a,b] := cs[i]! | continue
    let (seen,cost) := reach g (-a) removed i (min 256 (cutoff-used))
    used := used+cost
    if seen.contains b then
      removed := removed.set! i true
      stats := { stats with subsumed := stats.subsumed+1 }
  for i in [:cs.size] do
    if removed[i]! then continue
    let c := cs[i]!
    let mut d := c
    if c.length ≥ 3 && c.length ≤ 32 then
      for x in c do
        if d.length ≤ 1 || used+d.length ≥ limit then break
        used := used+d.length
        let (seen,cost) := reach g x removed cs.size (min 256 (limit-used))
        used := used+cost
        if seen.contains (-x) || d.any (fun y => x != y && seen.contains y) then
          d := d.erase x
          stats := { stats with strengthened := stats.strengthened+1 }
    out := out.push d
  return ⟨out.toList,used,stats⟩

/-- Literal occurrences for root-level vivification. A clause can only
shrink or disappear during a sweep. Old occurrence lists remain a
superset, and every propagation checks the current clause by ID. -/
abbrev Occurrences := HashMap Int (List Nat)

/-- Follow Counter::vivify_cl's candidate exclusion rule. Negate the
candidate one literal at a time, propagating each assumption before
choosing the next. If the rest of the formula forces a candidate literal
true or reaches conflict, the clause is redundant. A literal forced false
by the preceding assumptions may be left out of the replacement clause.

Outer none is budget exhaustion, inner none is a proved deletion. -/
private def tryClause (cs : Array (Option (List Int))) (occ : Occurrences)
    (roots : List Int) (skip : Nat) (candidate : List Int) (fuel : Nat) :
    Option (Option (List Int) × Nat) := do
  let mut left := fuel
  let mut trail : HashMap Int Unit := {}
  let mut pending := roots
  let mut rest := candidate
  let mut kept := []
  for _ in [:fuel] do
    guard (left > 0)
    left := left-1
    match pending with
    | [] =>
      let x :: xs := rest | return (some kept.reverse,left)
      rest := xs
      if trail.contains x then return (none,left)
      if trail.contains (-x) then continue
      kept := x :: kept
      pending := [-x]
    | a :: tail =>
      pending := tail
      if trail.contains a then continue
      if trail.contains (-a) then return (none,left)
      trail := trail.insert a ()
      for j in occ.findD (-a) [] do
        guard (left > 0)
        left := left-1
        if j == skip then continue
        let some row := cs[j]! | continue
        let mut unit := 0
        let mut openOrSat := false
        for y in row do
          guard (left > 0)
          left := left-1
          if trail.contains y then
            openOrSat := true
            break
          if trail.contains (-y) then continue
          if unit != 0 then
            openOrSat := true
            break
          unit := y
        if openOrSat then continue
        if unit == 0 then return (none,left)
        pending := unit :: pending
  none

/-- Bounded asymmetric tautology elimination and literal strengthening.
Apply changes sequentially so two duplicates cannot justify deleting
each other. At level zero a newly derived unit is safe for later trials. -/
def asymmetric (p : Preprocess.Result) (fuel : Nat) : Preprocess.Result := Id.run do
  let setup := 3 * volume p.rows
  if p.used + setup ≥ fuel then return p
  let mut cs : Array (Option (List Int)) := #[]
  let mut occ : Occurrences := {}
  let mut roots := []
  for c in p.rows do
    if c.isEmpty then return { p with rows := [[]], used := p.used+setup }
    if let [x] := c then roots := x :: roots
    for x in c do occ := occ.insert x (cs.size :: occ.findD x [])
    cs := cs.push (some c)
  let mut stats := p.stats
  let mut used := p.used+setup
  for i in [:cs.size] do
    if used ≥ fuel then break
    let some c := cs[i]! | continue
    if c.length < 3 then continue
    let some (result,left) := tryClause cs occ roots i c (fuel-used) |
      used := fuel
      break
    used := fuel-left
    match result with
    | none =>
      cs := cs.set! i none
      stats := { stats with subsumed := stats.subsumed+1 }
    | some row =>
      if row.length == c.length then continue
      stats := { stats with vivified := stats.vivified + (c.length-row.length) }
      if row.isEmpty then return ⟨[[]],used,stats⟩
      if let [x] := row then roots := x :: roots
      cs := cs.set! i (some row)
  let mut out := #[]
  for c in cs do
    if let some row := c then out := out.push row
  return ⟨out.toList,used,stats⟩

def run (n : Nat) (rows : Rows) (fuel : Nat) : Option Preprocess.Result := do
  let size := volume rows
  let base := 16*size
  guard (base < fuel && size ≤ 1000000)
  guard (rows.all fun c => c.all fun x => 0 < x.natAbs && x.natAbs ≤ n)
  if rows.any List.isEmpty then return ⟨[[]],base,{}⟩
  let (short,a) := resolve rows ((fuel-base)/4)
  if short.any List.isEmpty then return ⟨[[]],base+a,{}⟩
  let rs := short ++ rows
  let (extra,b) := hyper rs ((fuel-base-a)/3)
  let reduced := reduce ⟨extra ++ rs,base+a+b,{}⟩ fuel
  let cap := min 250000 ((fuel-reduced.used)/2)
  return asymmetric reduced (reduced.used+cap)

end Direct.Advanced
