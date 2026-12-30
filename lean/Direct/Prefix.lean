-- SPDX-License-Identifier: MIT
import Direct.Shared
import Direct.OrbitKey
import Direct.Join
import Direct.Algebraic
import Direct.Input
import Direct.Reduce

/- SAT-guided conditioning from direct_count/control/prefix.hpp.
The witness solver learns under an increasing set of blocking clauses.
The conditioning trail sees only original rows, even at level zero. -/
namespace Direct.Prefix
open Lean Certify

inductive Backend where
  | portfolio | shared | joins | diagram
deriving BEq, Repr, Inhabited

structure Config where
  backend : Backend := .portfolio
  signedKeys : Bool := false
  /-- Empty selects the most active coordinates automatically. -/
  indicators : List Nat := []
  maxIndicators : Nat := 1024
  maxPrefixes : Nat := 250000
  maxBlocked : Nat := 8000000
  cacheBytes : Nat := 33554432
  /-- Per early residual. The final depth can spend all remaining fuel. -/
  probeFuel : Nat := 1000000
deriving Repr, Inhabited

structure Stats where
  dense : Nat := 0
  diagrams : Nat := 0
  searches : Nat := 0
  prefixes : Nat := 0
  blocked : Nat := 0
  hits : Nat := 0
  attempts : Nat := 0
  queries : Nat := 0
  implied : Nat := 0
  overlaps : Nat := 0
  used : Nat := 0
deriving Repr, Inhabited

private def rank (score : Array Nat) (xs : Array Nat) : Array Nat :=
  xs.qsort fun a b => score[a]! > score[b]! || (score[a]! == score[b]! && a < b)

/-- Prefer inputs of verified OR gates when fewer primary variables
control many guards. This only changes the deterministic decision order. -/
private def selectOrder (n : Nat) (rows : Search.Rows) (cfg : Config) :
    Option (Array Nat) := do
  let mut score := Array.replicate (n+1) 0
  let mut binary : HashMap (Int × Int) Unit := {}
  for row in rows do
    let w := 1+256/row.length
    for x in row do score := score.modify x.natAbs (·+w)
    if let [a,b] := row then binary := binary.insert (Reduce.key a b) ()
  let mut order := #[]
  let cap := min 1024 cfg.maxIndicators
  if cfg.indicators.isEmpty then
    for v in [1:n+1] do
      if score[v]! > 0 then order := order.push v
    order := (rank score order).extract 0 (min 32 cap)
  else
    guard (cfg.indicators.length ≤ cap)
    for v in cfg.indicators do
      guard (score.getD v 0 > 0 && !order.contains v)
      order := order.push v
    order := rank score order
  guard (!order.isEmpty || rows.isEmpty || rows.any List.isEmpty)
  if !cfg.indicators.isEmpty then return order
  let mut guards := Array.replicate (n+1) false
  for v in order do guards := guards.set! v true
  let mut weight := Array.replicate (n+1) 0
  for row in rows do
    let y :: xs := row.reverse | continue
    if y ≥ 0 || !guards[y.natAbs]! || xs.length < 2 then continue
    if xs.all (fun x => binary.contains (Reduce.key (-y) (-x))) then
      for x in xs do weight := weight.modify x.natAbs (·+score[y.natAbs]!)
  let mut primary := #[]
  for v in [1:n+1] do
    if weight[v]! > 0 then primary := primary.push v
  if primary.size > 2 && primary.size < order.size then return rank weight primary
  return order

/-- Only the root conflict flag closes a partition. A timeout, including
during conflict analysis, declines the entire call. -/
def solve (start : Trail.State) : Option (Trail.State × Bool) := do
  let mut t := start
  for _ in [:min 1000001 (start.db.left+1)] do
    let (u,unsat) ← Trail.settle t
    if unsat then return (u,true)
    guard (u.conflicts ≤ start.conflicts+100000 && u.db.values.size ≤ u.db.left)
    let x := Jump.choose u.db
    t := { u with db := { u.db with left := u.db.left-u.db.values.size } }
    if x == 0 then return (t,false)
    t := Trail.decide t x
  none

/-- Root literals have already passed through the watch lists. Remove
false literals before attaching a new blocker and enqueue units now. -/
private def block (s : Trail.State) (cube : List Int) (left : Nat) :
    Option Trail.State := do
  let db := Jump.backtrack { s.db with left } 0
  let mut row := []
  for x in cube do
    let y := db.values[x.natAbs]!
    guard (y == 0 || y == x)
    if y == 0 then row := (-x) :: row
  let db := match row with
    | [] => { db with bad := some [] }
    | [x] => Jump.enqueue db x (some row)
    | _ => Jump.attach db row
  return { s with db, original := row :: s.original }

/-- The witness solver never sees the generated factors. A failed
contraction spends only its assigned allowance, leaving the unmodified
core available for the next method. -/
private def coreCount (n : Nat) (rs : Search.Rows) (quota : Nat) (mode : Backend) :
    Option (Answer × Nat × Backend) := do
  let mut left := quota
  if mode != .shared then
    let cost := n+Search.volume rs
    guard (cost < left)
    left := left-cost
    let i : Input := { vars := n, cnf := rs.map (fun row => row.map fun x => ⟨x.natAbs,decide (x > 0)⟩) }
    if mode == .joins || mode == .portfolio then
      let k := if mode == .joins then left else left/4
      if let some (a,_,used) := Join.measure i k then return (a,quota-left+used,.joins)
      left := left-k
    if mode == .diagram || mode == .portfolio then
      let k := if mode == .diagram then left else left/3
      if let some (a,_,used) := Algebraic.measure i k then return (a,quota-left+used,.diagram)
      left := left-k
  guard (mode == .shared || mode == .portfolio)
  let (a,st) ← Shared.count { vars := n, cnf := [] } rs left
  return (a,quota-left+st.used,.shared)

/-- First-occurrence relabeling preserves clause boundaries and signs.
Store only the active core's count. The free factor can vary by cube. -/
private def residual (rows : Search.Rows) (db : Jump.State) (cache : Cache.State)
    (quota : Nat) (mode : Backend) (signedKeys : Bool) : Option (Option Nat × Cache.State × Nat × Backend) := do
  let mut ids := Array.replicate db.values.size (0 : Nat)
  let mut n : Nat := 0
  let mut core := #[]
  for row in rows do
    if row.any (fun x => db.values[x.natAbs]! == x) then continue
    let mut out := #[]
    for x in row do
      if db.values[x.natAbs]! != 0 then continue
      if ids[x.natAbs]! == 0 then
        n := n+1
        ids := ids.set! x.natAbs n
      let v : Int := ids[x.natAbs]!
      out := out.push (if x > 0 then v else -v)
    guard (!out.isEmpty)
    core := core.push out.toList
  let free := db.values.size-1-db.trail.size-n
  if core.isEmpty then return (some (2^free),cache,0,.portfolio)
  let rs := core.toList
  let extra := if signedKeys then OrbitKey.charge n rs else 0
  if extra > quota || (signedKeys && n > 3000) then return (none,cache,quota,.portfolio)
  let key := if signedKeys then OrbitKey.key n rs else Cache.pack rs
  let (memo,c) := Cache.lookupKey cache key
  if let some a := memo then return (some (a.full <<< free),c,extra,.portfolio)
  let some (a,used,via) := coreCount n rs (quota-extra) mode |
    return (none,c,quota,.portfolio)
  guard (a.models > 0 && used+extra ≤ quota)
  let c := Cache.insertKey c key ⟨a.models,a.projections,a.numerator⟩
  return (some (a.models <<< free),c,used+extra,via)

private structure Path where
  code : Nat := 1
  cube : List Int := []
  implied : Nat := 0

private def extend (order : Array Nat) (values : Array Int) (depth target : Nat)
    (start : Jump.State) (p : Path) : Option (Jump.State × Path) := do
  let mut db := start
  let mut path := p.code
  let mut cube := p.cube
  let mut implied := p.implied
  for j in [depth:target] do
    let v := order[j]!
    let x := values[v]!
    guard (x.natAbs == v)
    if db.values[v]! == x then
      implied := implied+1
      continue
    guard (db.values[v]! == 0)
    cube := x :: cube
    path := 2*path+(decide (x > 0)).toNat
    db ← Jump.propagate (Jump.enqueue { db with level := db.level+1 } x none)
    guard db.bad.isNone
  return (db,⟨path,cube,implied⟩)

private def sample (rows : Search.Rows) (order : Array Nat) (cfg : Config)
    (model : Trail.State) (root : Jump.State) (memo : Cache.State)
    (ancestors : HashMap Nat Unit) (st : Stats) (scan : Nat) :
    Option (Jump.State × Cache.State × Stats × Path × Nat) := do
  let cost := model.db.values.size+40*order.size
  guard (cost ≤ model.db.left)
  let mut db ← Jump.propagate { root with left := model.db.left-cost }
  guard db.bad.isNone
  let mut p : Path := {}
  let mut stats := st
  let mut cache := memo
  let mut depth := 0
  for step in [1:5] do
    let target := (step*order.size+3)/4
    if target == depth && step < 4 then continue
    let (next,q) ← extend order model.db.values depth target db p
    db := next
    p := q
    depth := target
    if ancestors.contains p.code then
      stats := { stats with overlaps := stats.overlaps+1 }
      continue
    guard (scan ≤ db.left)
    let left := db.left-scan
    let quota := if target == order.size then left else min cfg.probeFuel left
    stats := { stats with attempts := stats.attempts+1 }
    let (z,c,used,via) ← residual rows db cache quota cfg.backend cfg.signedKeys
    stats := { stats with dense := stats.dense+(via == .joins).toNat,
                          diagrams := stats.diagrams+(via == .diagram).toNat,
                          searches := stats.searches+(via == .shared).toNat }
    cache := c
    db := { db with left := left-used }
    let some amount := z | continue
    return (db,cache,stats,p,amount)
  none

private def mark (seen : HashMap Nat Unit) (p : Path) : HashMap Nat Unit := Id.run do
  let mut ancestors := seen
  let mut path := p.code
  for _ in [:p.cube.length+1] do
    if ancestors.contains path then break
    ancestors := ancestors.insert path ()
    path := path/2
  return ancestors

/-- Sign paths start with a sentinel bit. The next decision variable
depends only on previous decisions and unit propagation in the original
formula. Mark every ancestor of a counted path so that a later, cheaper
coarse residual cannot count one of its descendants again. Conversely,
the SAT blocker excludes every extension of an accepted path. -/
def count (i : Input) (fuel : Nat) (cfg : Config := {}) : Option (Answer × Stats) := do
  guard (i.weights.isNone && i.vars ≤ 2000000 && i.cnf.length ≤ 250000)
  let setup := 8*(inputWork i+i.vars+1)+cfg.indicators.length
  guard (setup ≤ fuel)
  if let some shown := i.proj then
    guard (shown.all fun v => 0 < v && v ≤ i.vars)
    let mask := i.shown
    for v in [1:i.vars+1] do guard (inProj mask v)
  let rows ← Search.normalize i
  let order ← selectOrder i.vars rows cfg
  let mut sat ← Trail.setup i.vars rows (fuel-setup)
  let mut db ← Jump.setup i.vars rows sat.db.left
  sat := { sat with db := { sat.db with left := db.left } }
  let mut ancestors : HashMap Nat Unit := {}
  let mut cache : Cache.State := { maxBytes := cfg.cacheBytes }
  let mut stats : Stats := {}
  let mut total : Nat := 0
  let scan := 1+i.vars+4*Search.volume rows
  for _ in [:cfg.maxPrefixes+1] do
    let (model,unsat) ← solve sat
    stats := { stats with queries := stats.queries+1 }
    if unsat then
      return (⟨total,total,⟨total,0⟩,1⟩,
              { stats with used := fuel-model.db.left, hits := cache.hits })
    guard (stats.prefixes < cfg.maxPrefixes)
    let (next,c,u,p,amount) ← sample rows order cfg model db cache ancestors stats scan
    let blocked := u.blocked+p.cube.length
    guard (blocked ≤ cfg.maxBlocked)
    ancestors := mark ancestors p
    stats := { u with prefixes := u.prefixes+1, blocked, implied := u.implied+p.implied }
    total := total+amount
    sat ← block model p.cube next.left
    db := Jump.backtrack next 0
    cache := c
  none

def run (i : Input) (fuel : Nat) : Option Answer :=
  (count i fuel).map Prod.fst

end Direct.Prefix
