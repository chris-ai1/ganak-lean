-- SPDX-License-Identifier: MIT
import Direct.Learn

/- CDCL feasibility and implication discovery, following the propagation,
conflict and restart loop in src/counter.cpp. There are no model-blocking
clauses. Learned rows are consequences of this call's input only. -/
namespace Direct.Jump
open Lean Learn

abbrev Row := List Int

structure Result where
  sat : Bool
  learned : List Row
  jumps : Nat
  conflicts : Nat
  used : Nat
  restarts : Nat := 0
  decisions : Nat := 0
deriving Repr

structure Watched where
  row : Row
  a : Int
  b : Int
deriving Inhabited

/-- Optional accounting for learned long clauses. IDs absent from the
map are never eligible for in-place database reduction. -/
structure Usage where
  lbd : Nat
  used : Bool := false
  total : Nat := 0
deriving Inhabited, Repr

/-- Counter::minimize_uip_cl tracks the gain of binary minimization
across restarts and disables unproductive scans after its warmup. -/
structure BinaryStats where
  tried : Nat := 0
  removed : Nat := 0
deriving Inhabited, Repr

def BinaryStats.enabled (h : BinaryStats) :=
  h.tried ≤ 200000 || h.removed > 3*h.tried

structure State where
  values : Array Int
  phase : Array Bool
  activity : Array Nat
  watches : Array (List Nat)
  /-- False literal to (forced literal, reason ID). Unlike long watches
  these lists never move or need rebuilding on propagation. -/
  binary : Array (List (Int × Nat)) := #[]
  binaryStats : BinaryStats := {}
  clauses : Array Watched := #[]
  usage : HashMap Nat Usage := {}
  trail : Array Entry := #[]
  cursor : Nat := 0
  level : Nat := 0
  left : Nat
  bad : Option Row := none

def slot (x : Int) := 2*x.natAbs + (decide (x < 0)).toNat

def watch (ws : Array (List Nat)) (x : Int) (id : Nat) :=
  ws.modify (slot x) (id :: ·)

def attach (s : State) (r : Row) : State :=
  match r with
  | [a,b] =>
    let j := s.clauses.size
    let links := if s.binary.isEmpty then Array.replicate s.watches.size [] else s.binary
    let links := links.modify (slot a) ((b,j) :: ·)
    let links := links.modify (slot b) ((a,j) :: ·)
    { s with clauses := s.clauses.push ⟨r,a,b⟩, binary := links }
  | a :: b :: _ =>
    let j := s.clauses.size
    { s with clauses := s.clauses.push ⟨r,a,b⟩, watches := watch (watch s.watches a j) b j }
  | _ => s

def enqueue (s : State) (x : Int) (why : Option Row) : State :=
  { s with values := s.values.set! x.natAbs x, trail := s.trail.push ⟨x,s.level,why⟩ }

def setup (n : Nat) (rows : List Row) (fuel : Nat) : Option State := do
  guard (n ≤ 2000000 && fuel > n)
  let mut s : State := { values := Array.replicate (n+1) 0, phase := Array.replicate (n+1) true, activity := Array.replicate (n+1) 0, watches := Array.replicate (2*n+2) [], left := fuel-n }
  for r in rows do
    let cost := 1 + r.length
    guard (cost ≤ s.left)
    s := { s with left := s.left-cost }
    let mut signs : HashMap Nat Int := {}
    let mut normalized := #[]
    let mut taut := false
    for x in r do
      let v := x.natAbs
      guard (0 < v && v ≤ n)
      if let some prev := signs.get? v then
        if prev != x then taut := true
      else
        signs := signs.insert v x
        normalized := normalized.push x
    if taut then continue
    for x in normalized do
      s := { s with activity := s.activity.modify x.natAbs (·+1) }
    match normalized.toList with
    | [] => return { s with bad := some [] }
    | [x] =>
      if s.values[x.natAbs]! == -x then return { s with bad := some [x] }
      if s.values[x.natAbs]! == 0 then s := enqueue s x (some [x])
    | c => s := attach s c
  return s

/-- Process the bucket of the now false literal. Moving a watch never
invalidates a previous watch on rollback. Reattach the unvisited suffix
on conflict before returning the database to the search loop. -/
def visit (s : State) (x : Int) : Option State := do
  -- Each binary implication costs one visit. A satisfied edge needs
  -- neither the clause nor a scan for a replacement watch.
  let mut t := s
  for (other,id) in t.binary.getD (slot x) [] do
    guard (t.left > 0)
    t := { t with left := t.left-1 }
    let val := t.values[other.natAbs]!
    if val == other then continue
    let why := t.clauses[id]!.row
    if val != 0 then return { t with bad := some why }
    t := enqueue t other (some why)
  let pending := t.watches[slot x]!
  if pending.isEmpty then return t
  t := { t with watches := t.watches.set! (slot x) [] }
  let mut keep := []
  for id in pending do
    if t.bad.isSome then
      keep := id :: keep
      continue
    let c := t.clauses[id]!
    let other := if c.a == x then c.b else c.a
    let val := t.values[other.natAbs]!
    let cost := if val == other then 1 else 1 + c.row.length
    guard (t.left ≥ cost)
    t := { t with left := t.left-cost }
    if val != other then
      let alt := c.row.find? fun y => y != other && y != x && t.values[y.natAbs]! != -y
      if let some y := alt then
        t := { t with clauses := t.clauses.set! id ⟨c.row,other,y⟩, watches := watch t.watches y id }
        continue
      if let some u := t.usage.get? id then
        let stats := { u with used := true, total := u.total+1 }
        t := { t with usage := t.usage.insert id stats }
      if val == 0 then t := enqueue t other (some c.row)
      else t := { t with bad := some c.row }
    keep := id :: keep
  return { t with watches := t.watches.set! (slot x) keep }

def propagate (s : State) : Option State := do
  let mut t := s
  for _ in [:s.values.size] do
    if t.bad.isSome || t.cursor == t.trail.size then return t
    let x := t.trail[t.cursor]!.lit
    t ← visit { t with cursor := t.cursor+1 } (-x)
  none

/-- Phase saving and trail truncation at the learned clause's second
highest level. Entries already propagated at the target are retained. -/
def backtrack (s : State) (target : Nat) : State := Id.run do
  let mut t := s
  for _ in [:s.trail.size] do
    let some e := t.trail.back? | break
    if e.level ≤ target then break
    let v := e.lit.natAbs
    t := { t with values := t.values.set! v 0, phase := t.phase.set! v (decide (e.lit > 0)), trail := t.trail.pop }
  return { t with bad := none, level := target, cursor := min t.cursor t.trail.size }

/-- Positive ties use the smallest original variable. Incrementing the
bump geometrically gives recent conflicts more influence. -/
def choose (s : State) : Int := Id.run do
  let mut best := 0
  let mut score := 0
  for v in [1:s.values.size] do
    if s.values[v]! == 0 && s.activity[v]! > score then
      best := v
      score := s.activity[v]!
  return if s.phase[best]! then best else -(best : Int)

/-- Counter::create_uip_cl's optional reason activity pass. The first
literal is the UIP. For each of the others, bump its direct non-root
predecessors once per antecedent, including binary antecedents. -/
def bumpReasons (s : State) (c : Conflict) (bump : Nat) : Option State := do
  let _ :: rest := c.clause | return s
  if rest.isEmpty then return s
  guard (s.left ≥ s.trail.size)
  let mut left := s.left-s.trail.size
  let mut nonroot : HashMap Nat Entry := {}
  for e in s.trail do
    if e.level > 0 then nonroot := nonroot.insert e.lit.natAbs e
  let mut activity := s.activity
  for x in rest do
    let some e := nonroot.get? x.natAbs | continue
    let some row := e.reason | continue
    for y in row do
      guard (left > 0)
      left := left-1
      if y.natAbs != x.natAbs && nonroot.contains y.natAbs then
        activity := activity.modify y.natAbs (·+bump)
  return { s with activity, left }

/-- Counter::minimize_uip_cl_with_bins. Given a surviving literal x
and a binary clause (x ∨ y), resolve away -y from the learned clause.
Ignore pivots already removed by earlier resolutions. Keep the UIP
first, even if a different binary would make it redundant. The input
clause is the reverse-trail cut emitted by Learn.analyze. -/
def minimizeBinary (s : State) (c : Conflict) : Option (State × Conflict) := do
  let uip :: tail := c.clause | return (s,c)
  if !s.binaryStats.enabled then return (s,c)
  let stats := { s.binaryStats with tried := s.binaryStats.tried+1 }
  if tail.isEmpty || s.binary.isEmpty then return ({ s with binaryStats := stats },c)
  let count := tail.length
  guard (s.left ≥ count+1)
  let mut left := s.left-count-1
  let mut live : HashMap Int Unit := {}
  for x in tail do live := live.insert x ()
  for x in c.clause do
    if live.isEmpty then break
    if x != uip && !live.contains x then continue
    for (y,_) in s.binary.getD (slot x) [] do
      guard (left > 0)
      left := left-1
      if x != -y then live := live.erase (-y)
      if live.isEmpty then break
  if live.size == count then return ({ s with left, binaryStats := stats },c)
  -- A removed literal may have been the last witness of its level.
  -- Recompute both measures before any backtrack or restart decision.
  let stats := { stats with removed := stats.removed+(count-live.size) }
  let mut jump := 0
  let mut last := 0
  let mut lbd := 1
  if !live.isEmpty then
    guard (left ≥ s.trail.size)
    left := left-s.trail.size
    for e in s.trail do
      if live.contains (-e.lit) then
        if e.level != last then lbd := lbd+1
        last := e.level
        jump := e.level
  let clause := uip :: tail.filter live.contains
  return ({ s with left, binaryStats := stats },⟨clause,jump,lbd⟩)

def assertClause (s : State) (c : Conflict) (bump : Nat) : Option State := do
  let x :: rest := c.clause | none
  guard (c.jump < s.level)
  let mut t := backtrack s c.jump
  guard (t.values[x.natAbs]! == 0 && rest.all (fun y => t.values[y.natAbs]! == -y))
  for l in c.clause do t := { t with activity := t.activity.modify l.natAbs (·+bump) }
  return enqueue (attach t c.clause) x (some c.clause)

def run (n : Nat) (rows : List Row) (fuel : Nat) : Option Result := do
  let mut s ← setup n rows fuel
  let mut learned : Array Conflict := #[]
  let mut jumps := 0
  let mut conflicts := 0
  let mut restarts := 0
  let mut decisions := 0
  let mut next := 64
  let mut bump := 16
  for _ in [:fuel] do
    s ← propagate s
    if let some bad := s.bad then
      conflicts := conflicts+1
      if s.level == 0 then
        return ⟨false,[] :: learned.toList.map (·.clause),jumps,conflicts,fuel-s.left,restarts,decisions⟩
      let cost := 1 + s.trail.size + bad.length + learned.size
      guard (s.left ≥ cost)
      s := { s with left := s.left-cost }
      let raw ← analyze s.trail bad
      let (shortened,c) ← minimizeBinary s raw
      s := shortened
      if c.jump+1 < s.level then jumps := jumps+1
      learned := retain learned c 2048
      s ← assertClause s c bump
      bump := bump + 1 + bump/16
      if conflicts % 256 == 0 then
        s := { s with activity := s.activity.map (fun x => if x == 0 then 0 else 1 + x/65536) }
        bump := 16
      if conflicts ≥ next then
        -- Rebuild watches from the original rows and retained consequences.
        -- Old reasons live in the trail even when their clause is dropped.
        restarts := restarts+1
        next := conflicts + 64*(restarts+1)
        let root ← setup n (rows ++ learned.toList.map (·.clause)) s.left
        let saved := backtrack s 0
        s := { root with phase := saved.phase, activity := saved.activity, binaryStats := saved.binaryStats }
    else
      guard (s.left ≥ n+1)
      s := { s with left := s.left-(n+1) }
      let x := choose s
      if x == 0 then
        guard (rows.all fun r => r.any fun l => s.values[l.natAbs]! == l ||
          r.contains (-l))
        return ⟨true,learned.toList.map (·.clause),jumps,conflicts,fuel-s.left,restarts,decisions⟩
      decisions := decisions+1
      s := enqueue { s with level := s.level+1 } x none
  none
end Direct.Jump

