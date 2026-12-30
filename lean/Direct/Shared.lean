-- SPDX-License-Identifier: MIT
import Direct.Trail
import Direct.Score
import Direct.Compile
import Direct.Indexed
import Direct.Preprocess

/- Exact counting on the same watched trail as first-UIP learning.
A backjump invalidates all provisional sums at and above its target.
Only complete counts, indexed by the exact residual, survive. -/
namespace Direct.Shared
open Certify

/-- A component callback sees only its current unassigned scope and
residual clauses. It must restore all three observables in the original
numerator units. The outer search owns any scale and fixed literals. -/
structure ComponentDispatch where
  solve : Search.Config → Indexed.Part → Nat → Option (Search.Counts × String)
  minVars : Nat := 2
  maxVars : Nat := 32768
  maxCalls : Nat := 256
  allowance : Nat := 0
  perCall : Nat := 1000000
  atRoot : Bool := false

structure Stats where
  dispatched : Nat := 0
  accepted : Nat := 0
  allocated : Nat := 0
  afterDecision : Nat := 0
  methods : List (String × Nat) := []
  decisions : Nat := 0
  splits : Nat := 0
  retries : Nat := 0
  discarded : Nat := 0
  preserved : Nat := 0
  pruned : Nat := 0
  conflicts : Nat := 0
  jumps : Nat := 0
  learned : Nat := 0
  binaryTried : Nat := 0
  binaryRemoved : Nat := 0
  restarts : Nat := 0
  vivified : Nat := 0
  trimmed : Nat := 0
  reductions : Nat := 0
  locked : Nat := 0
  removed : Nat := 0
  peak : Nat := 0
  hits : Nat := 0
  evictions : Nat := 0
  used : Nat := 0
deriving Repr, Inhabited

structure Context where
  cfg : Search.Config
  ranks : Array Nat := #[]
  indexed : Bool := true
  deferJump : Bool := false
  scoring : Option Score.Config := none

structure Book where
  cache : Cache.State := {}
  stats : Stats := {}
  builder : Option Compile.State := none
  last : Compile.Ref := Compile.no

@[noinline] def Book.read (b : Book) (k : Cache.Key) : Option Search.Counts × Book :=
  let ⟨cache,stats,builder,last⟩ := b
  let (memo,c) := Cache.lookupKey cache k
  (memo,⟨c,stats,builder,last⟩)

@[noinline] def Book.remember (b : Book) (k : Cache.Key) (a : Search.Counts) (node : Nat) : Book :=
  let ⟨cache,stats,builder,last⟩ := b
  let c := Cache.insertKey cache k a node
  ⟨c,stats,builder,last⟩

def Book.close (b : Book) (t : Trail.State) : Book :=
  let s := b.stats
  { b with stats := { s with
    conflicts := s.conflicts+t.conflicts
    jumps := s.jumps+t.jumps
    learned := s.learned+t.learned
    binaryTried := s.binaryTried+t.db.binaryStats.tried
    binaryRemoved := s.binaryRemoved+t.db.binaryStats.removed
    reductions := s.reductions+t.reductions
    locked := s.locked+t.locked
    removed := s.removed+t.removed
    vivified := s.vivified+t.vivified
    trimmed := s.trimmed+t.trimmed
    restarts := s.restarts+t.restarts } }

structure Return where
  trail : Trail.State
  book : Book
  -- none asks an ancestor to restart its current level.
  answer : Option Search.Counts

def pick (ctx : Context) (p : Indexed.Part) (t : Trail.State) : Int := Id.run do
  let mut best := 0
  let mut shown := false
  let mut maxScore := 0
  for v in p.vars do
    let visible := inProj ctx.cfg.shown v
    if shown && !visible then continue
    let score := 16*t.db.activity[v]! + ctx.ranks.getD v 0
    if best == 0 || (visible && !shown) || score > maxScore then
      best := v
      maxScore := score
      shown := visible
  return if t.db.phase[best]! then best else -(best : Int)

/-- Restrict the original component, independently of the current
learned clause database. A learned implication may fix a formerly
free variable, so charge every assigned coordinate in this scope. -/
def residual (rows : Indexed.Problem) (vs : List Nat) (t : Trail.State) :
    Indexed.Problem × Search.Trail := Id.run do
  let mut fixed : Search.Trail := {}
  for v in vs do
    let x := t.db.values[v]!
    if x != 0 then fixed := fixed.insert v (decide (x > 0))
  return (Indexed.restrict rows fixed,fixed)

/-- The parent records its decision literal on the outgoing arc. All
other forced literals belong to this node, even after a retry. The
diagram stores one complete witness for each projected assignment. -/
@[noinline] def finish (b : Book) (answer : Search.Counts)
    (cfg : Search.Config) (vs : List Nat) (edge : Nat)
    (units : Search.Trail) (inc : Search.Incidence) (active : Compile.Ref) :
    Option Book := do
  let ⟨cache,stats,builder,last⟩ := b
  let some st := builder | return ⟨cache,stats,none,last⟩
  let mut fixed := #[]
  let mut free := #[]
  for v in vs do
    if v == edge then continue
    if let some value := units.find? v then
      fixed := fixed.push (if value then (v : Int) else -(v : Int))
    else if !inc.contains v then
      if inProj cfg.shown v then free := free.push v
      else fixed := fixed.push (-(v : Int))
  let (ref,next) ← Compile.conj st #[active] fixed free
  guard (ref.count == answer.visible)
  return ⟨cache,stats,some next,ref⟩

def tally (name : String) : List (String × Nat) → List (String × Nat)
  | [] => [(name,1)]
  | (n,k) :: rest => if name == n then (n,k+1) :: rest else (n,k) :: tally name rest

/-- Dispatch after component-cache lookup. A rejected method consumes
only its fixed slice of a single run-wide budget. No clauses or trail
assignments are changed. Diagram compilation needs an actual node and
therefore never uses a count-only answer. -/
def dispatch (cfg : Search.Config) (part : Indexed.Part) (t : Trail.State)
    (b : Book) (policy : Option ComponentDispatch) (nested branched : Bool) :
    Trail.State × Book × Option Search.Counts := Id.run do
  let some p := policy | return (t,b,none)
  if b.builder.isSome || (!p.atRoot && !nested) || b.stats.dispatched ≥ p.maxCalls then
    return (t,b,none)
  let n := part.vars.length
  if n < p.minVars || n > p.maxVars then return (t,b,none)
  let k := min (t.db.left/4) (min p.perCall (p.allowance-b.stats.allocated))
  if k < n+1 then return (t,b,none)
  let t := { t with db := { t.db with left := t.db.left-k } }
  let stats := { b.stats with dispatched := b.stats.dispatched+1, allocated := b.stats.allocated+k }
  let some (a,name) := p.solve cfg part k | return (t,{ b with stats },none)
  let stats := { stats with accepted := stats.accepted+1, afterDecision := stats.afterDecision+branched.toNat, methods := tally name stats.methods }
  return (t,{ b with stats },some a)

def visit (ctx : Context) (depth : Nat) (rows : Indexed.Problem) (vs : List Nat)
    (start : Trail.State) (ledger : Book) (edge : Nat)
    (policy : Option ComponentDispatch := none) (nested := false) (branched := false) : Option Return := do
  match depth with
  | 0 => none
  | d+1 =>
    let level := start.db.level
    let mut t := start
    let mut b := ledger
    let cost := vs.length + Search.volume rows.rows
    for _ in [:start.db.left+1] do
      let (stable,unsat) ← Trail.settle t
      t := stable
      if t.db.level < level then return ⟨t,b,none⟩
      if unsat then return ⟨t,{ b with last := Compile.no },some Search.zero⟩
      guard (t.db.level == level && t.db.left ≥ cost)
      t := { t with db := { t.db with left := t.db.left-cost } }
      let (problem,units) := residual rows vs t
      let rs := problem.rows
      let inc := Search.incidence rs
      guard (!rs.any List.isEmpty)
      let scalar := Search.outside ctx.cfg vs units inc
      if rs.isEmpty then
        b ← finish b scalar ctx.cfg vs edge units inc Compile.yes
        return ⟨t,b,some scalar⟩
      let key := if ctx.indexed then Indexed.key problem inc else Cache.pack rs
      let (memo,updated) := b.read key
      b := updated
      if let some a := memo then
        let mut ref := Compile.no
        if b.builder.isSome then
          let entry ← b.cache.table.find? key
          ref := ⟨entry.node,a.visible⟩
        let answer := Search.product scalar a
        b ← finish b answer ctx.cfg vs edge units inc ref
        return ⟨t,b,some answer⟩
      let parts := Indexed.components ctx.cfg problem inc
      let mut total := Search.one
      let mut active := Compile.no
      if parts.size > 1 then
        b := { b with stats := { b.stats with splits := b.stats.splits+1 } }
        let mut kids := #[]
        for p in parts do
          let sub ← Trail.setupWith (p.vars.foldl max 0) p.problem.rows t.db.left t.schedule
          let r ← visit ctx d p.problem p.vars sub b 0 policy true branched
          b := r.book.close r.trail
          if b.builder.isSome then kids := kids.push b.last
          let some a := r.answer | none
          t := { t with db := { t.db with left := r.trail.db.left } }
          total := Search.product total a
          if total.full == 0 then break
        if let some st := b.builder then
          let (ref,next) ← Compile.conj st kids #[] #[]
          active := ref
          b := { b with builder := some next }
      else
        let p := parts[0]!
        let (localTrail,localBook,solved) := dispatch ctx.cfg p t b policy nested branched
        t := localTrail
        b := localBook
        if let some z := solved then
          b := b.remember key z 0
          return ⟨t,b,some (Search.product scalar z)⟩
        let x := match ctx.scoring with
          | none => pick ctx p t
          | some cfg => Score.pick ctx.cfg { p with problem } t ctx.ranks inc cfg
        let stats := { b.stats with decisions := b.stats.decisions+1, peak := max (level+1) b.stats.peak }
        let first ← visit ctx d problem p.vars (Trail.decide t x) { b with stats } x.natAbs policy true true
        t := first.trail
        b := first.book
        if t.db.level < level then return ⟨t,b,none⟩
        let some a := first.answer |
          b := { b with stats := { b.stats with retries := b.stats.retries+1 } }
          continue
        t := Trail.undo t level
        let leftRef := b.last
        -- A same-level assertion leaves the ancestor decisions intact.
        -- Retain the completed side, including its original scalar. If x
        -- is now forced, the other side is empty. Otherwise only retry
        -- the unfinished side, with the new units still in its scope.
        let mut other := none
        for _ in [:t.db.left+1] do
          let second ← visit ctx d problem p.vars (Trail.decide t (-x)) b x.natAbs policy true true
          t := second.trail
          b := second.book
          if second.answer.isSome then
            other := second.answer
            break
          if !ctx.deferJump || t.db.level != level || t.db.bad.isSome ||
              t.db.values[x.natAbs]! == -x then
            b := { b with stats := { b.stats with discarded := b.stats.discarded+1 } }
            break
          let forced := t.db.values[x.natAbs]! == x
          b := { b with stats := { b.stats with preserved := b.stats.preserved+1, pruned := b.stats.pruned + (if forced then 1 else 0) } }
          if forced then
            b := { b with last := Compile.no }
            other := some Search.zero
            break
        if t.db.level < level then return ⟨t,b,none⟩
        let some c := other |
          b := { b with stats := { b.stats with retries := b.stats.retries+1 } }
          continue
        t := Trail.undo t level
        let visible := inProj ctx.cfg.shown x.natAbs
        total := Search.branches visible a c
        if let some st := b.builder then
          let right := if visible || leftRef.id == 0 then b.last else Compile.no
          let (ref,next) ← Compile.decideNode st x leftRef right
          active := ref
          b := { b with builder := some next }
      b := b.remember key total active.id
      let answer := Search.product scalar total
      b ← finish b answer ctx.cfg vs edge units inc active
      return ⟨t,b,some answer⟩
    none

def execute (i : Input) (rows : Search.Rows) (fuel : Nat)
    (ranks : Array Nat := #[]) (cache : Cache.State := {})
    (schedule : Schedule.Config := {}) (indexed := true) (record := false)
    (deferJump := false) (scoring : Option Score.Config := none)
    (policy : Option ComponentDispatch := none) :
    Option (Answer × Stats × Option BDNNF.Circuit) := do
  let cfg := (⟨i.shown,i.weights⟩ : Search.Config)
  let t ← Trail.setupWith i.vars rows fuel schedule
  let vs := (List.range i.vars).map (· + 1)
  -- Never carry answers across calls with different prices or projections.
  let cache : Cache.State := { maxEntries := cache.maxEntries, maxBytes := cache.maxBytes }
  let builder := if record then some ({ fuel } : Compile.State) else none
  let r ← visit ⟨cfg,ranks,indexed,deferJump,scoring⟩ (min 1024 (2*i.vars+2)) (Indexed.prepare rows) vs t { cache, builder } 0 policy
  let a ← r.answer
  let b := r.book.close r.trail
  let stats := { b.stats with hits := b.cache.hits, evictions := b.cache.evictions, used := fuel-r.trail.db.left }
  let answer : Answer := match i.weights with
    | none => ⟨a.full,a.visible,a.mass,1⟩
    | some w => ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
  let some st := b.builder | return (answer,stats,none)
  guard (st.nodes.size ≤ r.trail.db.left && b.last.count == answer.projections)
  let (nodes,root) := Compile.compact st.nodes b.last.id
  let proj := i.shown.map fun m => vs.filter (m.getD · false)
  let circuit := (⟨i.vars,proj,nodes,root,b.last.count⟩ : BDNNF.Circuit)
  return (answer,{ stats with used := stats.used+st.nodes.size },some circuit)

def count (i : Input) (rows : Search.Rows) (fuel : Nat)
    (ranks : Array Nat := #[]) (cache : Cache.State := {})
    (schedule : Schedule.Config := {}) (indexed := true)
    (deferJump := false) (scoring : Option Score.Config := none) : Option (Answer × Stats) := do
  let (answer,stats,_) ← execute i rows fuel ranks cache schedule indexed false deferJump scoring
  return (answer,stats)

def compileTrail (i : Input) (fuel : Nat) : Option BDNNF.Circuit := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let rows ← Search.normalize i
  let (_,_,some g) ← execute { i with weights := none } rows fuel (record := true) (deferJump := true) | none
  return g

end Direct.Shared

