-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Completed visible cubes at a dynamic restart. We keep positive pins
(model literals), unlike the blocking clauses in counter.cpp. The trail is
never constrained by these cubes. The current frontier is their complement
modulo dead regions. New counted regions are subtracted before resuming.
All counts here are unscaled, including prices of pinned variables. -/
namespace Direct.CubeLedger
open Lean Certify Search

abbrev Cube := List Int
abbrev Cover := List Cube

structure Entry where
  pins : Cube
  value : Counts
deriving Inhabited

structure Config where
  maximum : Nat := 128
  generators : Nat := 24
  probeDepth : Nat := 1
  work : Nat := 200000
  strengthen : Bool := true
  extend : Bool := true
  resolve : Bool := true
  symmetry : Bool := true
deriving Inhabited

structure Stats where
  merged : Nat := 0
  forced : Nat := 0
  extended : Nat := 0
  images : Nat := 0
  overlaps : Nat := 0
  probes : Nat := 0
  separations : Nat := 0
  cut : Nat := 0
  fragments : Nat := 0
  aborted : Nat := 0
  spent : Nat := 0
deriving Inhabited, Repr

def describe (s : Stats) :=
  s!"resolved {s.merged} forcedPins {s.forced} extensions {s.extended} images {s.images} overlaps {s.overlaps} probes {s.probes} separated {s.separations} cut {s.cut} fragments {s.fragments} aborted {s.aborted} ledgerUsed {s.spent}"

structure Meter where
  left : Nat
  stats : Stats := {}
deriving Inhabited

abbrev M := StateT Meter Option

def charge (n : Nat) : M Unit := do
  let s ← get
  guard (n ≤ s.left)
  set { s with left := s.left-n }

def record (f : Stats → Stats) : M Unit :=
  modify fun s => { s with stats := f s.stats }

/-- First violated literal partitions A minus B. Each new cube keeps
the earlier B literals true, so the pieces stay disjoint. Both inputs
contain at most one literal per variable. -/
def difference (a b : Cube) : Cover := Id.run do
  if b.any (fun x => a.contains (-x)) then return [a]
  let mut out := []
  let mut kept := a
  for x in b do
    if a.contains x then continue
    out := ((-x) :: kept) :: out
    kept := x :: kept
  return out

def subtract (todo : Cover) (pins : Cube) (limit : Nat) : M Cover := do
  let mut out := []
  let mut size := 0
  for q in todo do
    charge ((q.length+1)*(pins.length+1))
    let pieces := difference q pins
    size := size+pieces.length
    guard (size ≤ limit)
    if pieces != [q] then
      record fun s => { s with cut := s.cut+1, fragments := s.fragments+pieces.length }
    out := pieces.reverse ++ out
  return out.reverse

/-- Resolving complementary siblings is a union. It restores the
parent's three counts by addition even if the two prices differ. -/
def resolvePair (a b : Entry) : Option Entry := do
  guard (a.pins.length == b.pins.length)
  let [x] := a.pins.filter (fun y => !b.pins.contains y) | none
  guard (b.pins.contains (-x))
  return ⟨a.pins.erase x,branches true a.value b.value⟩

def insert (es : List Entry) (e : Entry) : M (List Entry) := do
  let mut todo := es
  let mut carry := e
  for _ in [:es.length+1] do
    let mut pos := 0
    let mut changed := false
    for other in todo do
      charge ((1+carry.pins.length)*(1+other.pins.length))
      if let some merged := resolvePair carry other then
        carry := merged
        todo := todo.eraseIdx pos
        record fun s => { s with merged := s.merged+1 }
        changed := true
        break
      pos := pos+1
    if !changed then return carry :: todo
  failure

/-- Bounded SAT test. A non-conflict at the depth limit means unknown.
The scratch trail inherits only root units and globally valid clauses. -/
def refuted (db : Jump.State) (depth : Nat) : M Bool := do
  charge (db.values.size+1)
  let t ← (show M Jump.State from do
    let some r := Jump.propagate { db with left := (← get).left } | failure
    modify fun s => { s with left := r.left }
    return r)
  if t.bad.isSome then return true
  match depth with
  | 0 => return false
  | d+1 =>
    let x := Jump.choose t
    if x == 0 then return false
    if !(← refuted (Jump.enqueue t x none) d) then return false
    refuted (Jump.enqueue t (-x) none) d

def impossible (root : Jump.State) (pins : Cube) (depth : Nat) : M Bool := do
  guard (root.level == 0)
  charge (1+pins.length)
  record fun s => { s with probes := s.probes+1 }
  let mut db := root
  for x in pins do
    let y := db.values[x.natAbs]!
    if y == -x then return true
    if y == 0 then db := Jump.enqueue db x none
  refuted db (min depth 5)

def tighten (root : Jump.State) (depth : Nat) (e : Entry) : M Entry := do
  let mut pins := e.pins
  for x in e.pins do
    let rest := pins.erase x
    if ← impossible root ((-x) :: rest) depth then
      pins := rest
      record fun s => { s with forced := s.forced+1 }
  return { e with pins }

/-- Exclude even partial overlaps. A syntactic contradiction is cheap.
Otherwise the intersection must be refuted by the permanent CNF. -/
def fresh (root : Jump.State) (depth : Nat) (entries : List Entry) (pins : Cube) : M Bool := do
  for e in entries do
    charge ((1+pins.length)*(1+e.pins.length))
    if pins.any (fun x => e.pins.contains (-x)) then continue
    if ← impossible root (pins ++ e.pins) depth then
      record fun s => { s with separations := s.separations+1 }
    else
      record fun s => { s with overlaps := s.overlaps+1 }
      return false
  return true

/-- Signed transpositions, single-coordinate and global complementation.
All are involutions. -/
structure Generator where
  a : Nat
  b : Nat
  flip : Bool
deriving Repr, Inhabited

def image (g : Generator) (x : Int) : Int :=
  let v := x.natAbs
  if g.a == 0 then -x
  else if v != g.a && v != g.b then x
  else
    let w : Int := if v == g.a then g.b else g.a
    if decide (x > 0) != g.flip then w else -w

def price (cfg : Search.Config) (x : Int) :=
  (literal cfg x.natAbs (decide (x > 0))).mass

def normalizeRow (xs : Cube) := (xs.toArray.qsort (· < ·)).toList

/-- Check the permutation on the entire clause set, the projection and
both signed prices. Denominators are one constant over all projections. -/
def certify (ctx : Search.Config) (n : Nat) (rows : Rows)
    (keys : HashMap Cube Unit) (g : Generator) : Bool := Id.run do
  for v in [1:n+1] do
    let x : Int := v
    let y := image g x
    if inProj ctx.shown v != inProj ctx.shown y.natAbs then return false
    if price ctx x != price ctx y || price ctx (-x) != price ctx (-y) then return false
  return rows.all fun row => keys.contains (normalizeRow (row.map (image g)))

def discover (ctx : Search.Config) (n : Nat) (rows : Rows) (limit : Nat) :
    M (Array Generator) := do
  let cost := 1+n+rows.foldl (fun s r => s+1+r.length*(2+r.length.log2)) 0
  if limit == 0 || cost > (← get).left/2 then return #[]
  charge cost
  let mut keys : HashMap Cube Unit := {}
  let mut active := Array.replicate (n+1) false
  for row in rows do
    keys := keys.insert (normalizeRow row) ()
    for x in row do active := active.set! x.natAbs true
  let mut out := #[]
  let global : Generator := ⟨0,0,true⟩
  charge cost
  if certify ctx n rows keys global then out := out.push global
  for a in [1:n+1] do
    if !active[a]! || !inProj ctx.shown a then continue
    for b in [a:n+1] do
      if !active[b]! || !inProj ctx.shown b then continue
      for flip in [false,true] do
        if a == b && !flip then continue
        if out.size ≥ limit || cost > (← get).left then return out
        charge cost
        let g := Generator.mk a b flip
        if certify ctx n rows keys g then out := out.push g
  return out

/-- When deleting x leaves every incident row satisfied by another
pin, flipping x bijects the two visible slices, including their hidden
extensions. Replace its price only after an exact Gaussian division.
A zero divisor gives no information unless both prices agree. -/
def sibling (ctx : Search.Config) (rows : Rows) (e : Entry) (x : Int) : Option Entry := do
  let pins := e.pins.erase x
  guard (rows.all fun r => (!r.contains x && !r.contains (-x)) || r.any pins.contains)
  let a := price ctx x
  let b := price ctx (-x)
  let other := (-x) :: pins
  if a == b then return ⟨other,e.value⟩
  let d := a.re*a.re+a.im*a.im
  guard (d > 0)
  let p := e.value.mass * (⟨a.re,-a.im⟩ : Gauss)
  guard (p.re%d == 0 && p.im%d == 0)
  let mass := (⟨p.re/d,p.im/d⟩ : Gauss)*b
  return ⟨other,{ e.value with mass }⟩

structure Archive where
  entries : List Entry := []
  complete : Bool := true
  generators : Array Generator := #[]
  stats : Stats := {}
deriving Inhabited

def init (ctx : Search.Config) (n : Nat) (rows : Rows) (limit : Nat) (cfg : Config) :
    Archive × Nat := Id.run do
  if !cfg.symmetry || cfg.maximum == 0 then return ({},limit)
  let cap := min cfg.work (limit/16)
  let some (gs,t) := (discover ctx n rows (min 128 cfg.generators)).run { left := cap } |
    return ({ stats := { spent := cap, aborted := 1 } },limit-cap)
  return ({ generators := gs, stats := { spent := cap-t.left } },limit-cap+t.left)

def remember (a : Archive) (cfg : Config) (pins : Cube) (c : Counts) : Archive :=
  if !a.complete || c.full == 0 then a
  else if a.entries.length ≥ min 1024 cfg.maximum || pins.length > 512 then
    -- Without a complete history we may no longer certify disjointness.
    { a with entries := [], complete := false }
  else { a with entries := ⟨pins,c⟩ :: a.entries }

structure Partition where
  entries : List Entry
  pending : Cover
  total : Counts

structure Environment where
  root : Jump.State
  cfg : Config
  ctx : Search.Config
  rows : Rows
  limit : Nat

def admit (env : Environment) (p : Partition) (candidate : Entry) (symm : Bool) :
    M Partition := do
  if p.entries.length ≥ min 1024 env.cfg.maximum then return p
  if !(← fresh env.root env.cfg.probeDepth p.entries candidate.pins) then return p
  let todo ← subtract p.pending candidate.pins env.limit
  let es ← if env.cfg.resolve then insert p.entries candidate else pure (candidate :: p.entries)
  record fun s => if symm then { s with images := s.images+1 }
                  else { s with extended := s.extended+1 }
  return ⟨es,todo,branches true p.total candidate.value⟩

def expand (env : Environment) (p : Partition) (e : Entry) (gs : Array Generator) :
    M Partition := do
  let mut state := p
  if env.cfg.extend then
    let size := volume env.rows
    for x in e.pins do
      if state.pending.isEmpty then return state
      charge ((1+e.pins.length)*size)
      if let some other := sibling env.ctx env.rows e x then
        state ← admit env state other false
  for g in gs do
    if state.pending.isEmpty then return state
    charge ((1+e.pins.length)^2)
    let pins := e.pins.map (image g)
    if pins.all e.pins.contains then continue
    state ← admit env state ⟨pins,e.value⟩ true
  return state

def transform (env : Environment) (archive : Archive) (todo : Cover) (total : Counts) :
    M Partition := do
  let mut es := []
  for e in archive.entries do
    let q ← if env.cfg.strengthen then tighten env.root env.cfg.probeDepth e else pure e
    es ← if env.cfg.resolve then insert es q else pure (q :: es)
  let mut p : Partition := ⟨es,todo,total⟩
  for e in es do
    if p.pending.isEmpty then break
    p ← expand env p e archive.generators
  return p

/-- A restart commits the whole transformation or none of it. Failed
optional work consumes its allowance and preserves both the original
frontier and completed counts. The root trail remains unchanged. -/
def restart (env : Environment) (archive : Archive) (todo : Cover) (total : Counts) :
    Archive × Cover × Counts × Nat := Id.run do
  let left := env.root.left
  if !archive.complete || archive.entries.isEmpty || env.root.bad.isSome then
    return (archive,todo,total,left)
  let cap := min env.cfg.work (left/8)
  let initial : Meter := ⟨cap,archive.stats⟩
  let some (p,t) := (transform env archive todo total).run initial |
    let s := { archive.stats with aborted := archive.stats.aborted+1, spent := archive.stats.spent+cap }
    return ({ archive with stats := s },todo,total,left-cap)
  let used := cap-t.left
  let s := { t.stats with spent := t.stats.spent+used }
  return ({ archive with entries := p.entries, stats := s },p.pending,p.total,left-used)

end Direct.CubeLedger
