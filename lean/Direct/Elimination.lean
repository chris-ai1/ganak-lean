-- SPDX-License-Identifier: MIT
import Direct.Order
import Direct.Input

/- Bounded dense elimination based on src/direct_count/elimination/count.cpp.
A factor's low bit names its earliest variable in elimination order.
All hidden variables are eliminated first. Until that boundary, cells
store full multiplicity and existence. Only visible sums accumulate
distinct projections and literal prices. -/
namespace Direct.Tables
open Certify Search Lean

structure Factor where
  vars : Array Nat
  cells : Array Counts
deriving Inhabited

abbrev Buckets := Array (List Factor)

/-- If both slices agree in all three observables, leave the variable
in the order but discard its coordinate from this factor. -/
def shrink (f : Factor) : Factor := Id.run do
  let mut vs := f.vars
  let mut a := f.cells
  for k in [:vs.size] do
    let j := f.vars.size-1-k
    let bit := 2^j
    let mut same := true
    for m in [:a.size] do
      if m &&& bit == 0 && a[m]! != a[m+bit]! then
        same := false
        break
    if same then
      vs := vs.eraseIdxIfInBounds j
      let mut small := #[]
      for m in [:a.size] do
        if m &&& bit == 0 then small := small.push a[m]!
      a := small
  return ⟨vs,a⟩

def project (mask : Nat) (bits : Array Nat) : Nat := Id.run do
  let mut key := 0
  for b in bits.reverse do
    key := 2*key + if mask &&& b == 0 then 0 else 1
  return key

def join (rank : Array Nat) (cfg : Config) (v : Nat) (bucket : List Factor) (fuel : Nat) :
    Option (Factor × Nat) := do
  let mut ns := #[]
  let mut cost := 1
  for f in bucket do
    guard (f.vars[0]? == some v)
    cost := cost + f.vars.size + 1
    for j in [1:f.vars.size] do
      let w := f.vars[j]!
      if !ns.contains w then ns := ns.push w
      guard (ns.size ≤ 8)
  let size := 2^ns.size
  cost := (cost*2+ns.size+1)*size
  guard (cost ≤ fuel)
  ns := ns.qsort (fun x y => rank[x]! < rank[y]!)
  let mut plans := #[]
  for f in bucket do
    let mut bits := #[]
    for j in [1:f.vars.size] do
      let pos ← ns.finIdxOf? f.vars[j]!
      bits := bits.push (2 ^ pos.val)
    plans := plans.push (bits,f.cells)
  let mut result := #[]
  let lo := literal cfg v false
  let hi := literal cfg v true
  for m in [:size] do
    let mut a := lo
    let mut b := hi
    for (bits,cells) in plans do
      let j := 2*project m bits
      a := product a cells[j]!
      b := product b cells[j+1]!
      if a.full == 0 && b.full == 0 then break
    result := result.push (branches (inProj cfg.shown v) a b)
  return (shrink ⟨ns,result⟩,fuel-cost)

def sequence (i : Input) (cfg : Config) (order : Order.Elimination) :
    Option (Array Nat × Array Nat) := do
  let mut vs := order.order
  for v in [1:i.vars+1] do
    if order.bags[v]!.isEmpty then vs := vs.push v
  -- A variable can be last in its component and have an empty bag.
  let mut rank := Array.replicate (i.vars+1) i.vars
  let mut seq := #[]
  for shown in [false,true] do
    for v in vs do
      if inProj cfg.shown v == shown && rank[v]! == i.vars then
        rank := rank.set! v seq.size
        seq := seq.push v
  guard (seq.size == i.vars)
  return (rank,seq)

abbrev Groups := HashMap (List Nat) (List Nat)
def groupRows (rank : Array Nat) (rows : Rows) : Groups := Id.run do
  let mut groups : HashMap (List Nat) (List Nat) := {}
  for row in rows do
    let sorted := (row.foldl Array.push #[]).qsort (fun x y => rank[x.natAbs]! < rank[y.natAbs]!)
    let key := (sorted.map Int.natAbs).toList
    let mut mask := 0
    for x in sorted.reverse do mask := 2*mask + if x < 0 then 1 else 0
    groups := groups.insert key (mask :: groups.getD key [])
  return groups

def makeBuckets (i : Input) (rank : Array Nat) (groups : Groups) (fuel : Nat) :
    Option (Buckets × Nat × Nat) := do
  let mut left := fuel
  let mut buckets : Buckets := Array.replicate i.vars []
  let mut live := 0
  for (key,bad) in groups.toList do
    let vars := key.foldl Array.push #[]
    let size := 2^vars.size
    live := live+size
    guard (size ≤ left && live ≤ 2000000)
    left := left-size
    let mut cells := Array.replicate size one
    for m in bad do cells := cells.set! m zero
    let f : Factor := ⟨vars,cells⟩
    buckets := buckets.modify rank[vars[0]!]! (f :: ·)
  return (buckets,live,left)

def evaluate (i : Input) (cfg : Config) (rank seq : Array Nat) (start : Buckets)
    (cells fuel : Nat) : Option Counts := do
  let mut left := fuel
  let mut buckets := start
  let mut live := cells
  let mut scalar := one
  for k in [:seq.size] do
    let v := seq[k]!
    let bucket := buckets[k]!
    buckets := buckets.set! k []
    if bucket.isEmpty then
      scalar := product scalar (unconstrained cfg v)
      continue
    for f in bucket do live := live-f.cells.size
    let (f,remaining) ← join rank cfg v bucket left
    left := remaining
    if f.vars.isEmpty then
      scalar := product scalar f.cells[0]!
      if scalar.full == 0 then return zero
    else
      -- Generated scopes are sorted by elimination rank.
      let j := rank[f.vars[0]!]!
      guard (k < j && j < i.vars)
      live := live+f.cells.size
      guard (live ≤ 2000000)
      buckets := buckets.modify j (f :: ·)
  return scalar

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 200000 && inputWork i + i.vars < fuel)
  let rows ← normalize i
  if rows.any List.isEmpty then return ⟨0,0,.zero,1⟩
  guard (rows.length ≤ 500000 && rows.all fun c => c.length ≤ 8)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let order ← Order.eliminate i.vars rows (fuel-inputWork i-i.vars)
  let (rank,seq) ← sequence i cfg order
  let (buckets,live,left) ← makeBuckets i rank (groupRows rank rows) order.left
  let scalar ← evaluate i cfg rank seq buckets live left
  match i.weights with
  | none => return ⟨scalar.full,scalar.visible,scalar.mass,1⟩
  | some w => return ⟨scalar.full,scalar.visible,w.scale*scalar.mass,w.total i.vars (inProj cfg.shown)⟩

/- Partial elimination, following elimination/count.cpp. Fresh OR bits
extend each satisfying assignment uniquely. A gate can be shown if both
inputs are shown, since this preserves the bijection on projections.
A hidden input instead makes the gate existential. -/
private def encode (i : Input) (rows : Rows) : Option (Input × Config × Rows) := do
  let mut n := i.vars
  let mut shown := i.shown
  let mut out := #[]
  for row in rows do
    let mut r := row.reverse
    -- Fold the shown literals together first. Otherwise a single hidden
    -- tail literal can turn the whole chain existential and create an
    -- unnecessarily wide separator during hidden-variable elimination.
    if row.length > 9 && shown.isSome then
      let visible := fun (x : Int) => inProj shown x.natAbs
      r := r.filter visible ++ r.filter (fun x => !visible x)
    for _ in [:row.length-9] do
      let b :: a :: rest := r | none
      guard (n < 200000 && out.size+3 < 500000)
      n := n+1
      let y : Int := n
      if let some flags := shown then
        shown := some (flags.push (flags[a.natAbs]! && flags[b.natAbs]!))
      out := ((out.push [-a,y]).push [-b,y]).push [a,b,-y]
      r := y :: rest
    guard (out.size < 500000)
    out := out.push r.reverse
  -- Weighting.weights defaults to unit prices beyond the original array.
  let weights := i.weights.map fun w => { w with num := w.num.extract 0 (i.vars+1) }
  return ({i with vars := n},⟨shown,weights⟩,out.toList)

private structure Piece where
  vars : Array Nat
  factors : Array Factor
  pivot : Nat

/-- Components must include intermediate factors. Pick a visible pivot
whenever possible so the two branches have disjoint projected supports. -/
private def pieces (cfg : Config) (rank vs : Array Nat) (fs : Array Factor) :
    Counts × Array Piece := Id.run do
  let mut inc : Incidence := {}
  for j in [:fs.size] do
    for v in fs[j]!.vars do inc := inc.insert v (j :: inc.getD v [])
  let mut scalar := one
  let mut parts := #[]
  let mut visited := Array.replicate fs.size false
  let mut seen : HashMap Nat Unit := {}
  for v in vs do
    if !inc.contains v then
      scalar := product scalar (unconstrained cfg v)
      continue
    if seen.contains v then continue
    seen := seen.insert v ()
    let mut queue := #[v]
    let mut group := #[]
    let mut best := 0
    let mut pivot := v
    for j in [:vs.size] do
      if j ≥ queue.size then break
      let x := queue[j]!
      let mut score := if inProj cfg.shown x then 512*fs.size else 0
      for id in inc.getD x [] do
        let f := fs[id]!
        score := score+2^(9-f.vars.size)
        if visited[id]! then continue
        visited := visited.set! id true
        group := group.push f
        for y in f.vars do
          if !seen.contains y then
            seen := seen.insert y ()
            queue := queue.push y
      if score > best then
        pivot := x
        best := score
    parts := parts.push (⟨queue.qsort (fun x y => rank[x]! < rank[y]!),group,pivot⟩ : Piece)
  return (scalar,parts)

/-- Restrict a coordinate without losing multiplicities of earlier sums. -/
private def slice (f : Factor) (v : Nat) (b : Bool) : Factor := Id.run do
  let some j := f.vars.finIdxOf? v | return f
  let mut a := #[]
  for m in [:f.cells.size] do
    if m.testBit j.val == b then a := a.push f.cells[m]!
  return shrink ⟨f.vars.eraseIdx j.val,a⟩

private def fits (bucket : List Factor) : Bool := Id.run do
  let mut scope := #[]
  for f in bucket do
    for v in f.vars do
      if !scope.contains v then scope := scope.push v
      if scope.size > 9 then return false
  return true

/-- Resume bounded joins after conditioning. The rank order is inherited
by every subproblem. Scalars from before the split stay outside the sum.
Fuel passes from the first child to the second and then to the next part. -/
private def residual (cfg : Config) (rank vs : Array Nat) (fs : Array Factor)
    (fuel depth inherited : Nat) : Option (Counts × Nat) := do
  let mut left := fuel
  let mut live := 0
  let mut pending : HashMap Nat (List Factor) := {}
  let mut scalar := one
  guard (inherited+fs.size ≤ 2000000 && vs.size+1 ≤ left)
  left := left-vs.size-1
  for f in fs do
    guard (f.vars.size+1 ≤ left)
    left := left-f.vars.size-1
    if f.vars.isEmpty then
      scalar := product scalar f.cells[0]!
      if scalar.full == 0 then return (zero,left)
    else
      let v := f.vars[0]!
      pending := pending.insert v (f :: pending.getD v [])
      live := live+f.cells.size
  guard (live ≤ 2000000)
  for k in [:vs.size] do
    let v := vs[k]!
    let bucket := pending.getD v []
    if bucket.isEmpty then
      scalar := product scalar (unconstrained cfg v)
    else if fits bucket then
      pending := pending.erase v
      for f in bucket do live := live-f.cells.size
      let (out,remaining) ← join rank cfg v bucket left
      left := remaining
      if out.vars.isEmpty then
        scalar := product scalar out.cells[0]!
        if scalar.full == 0 then return (zero,left)
      else
        live := live+out.cells.size
        guard (live ≤ 2000000)
        let w := out.vars[0]!
        pending := pending.insert w (out :: pending.getD w [])
    else
      match depth with
      | 0 => none
      | d+1 =>
        let tail := vs.extract k vs.size
        let mut rest := #[]
        for x in tail do
          for f in pending.getD x [] do rest := rest.push f
        let cost := 20*(tail.size+rest.size)+live
        guard (cost ≤ left)
        left := left-cost
        let (free,parts) := pieces cfg rank tail rest
        scalar := product scalar free
        for p in parts do
          let vars := p.vars.filter (· != p.pivot)
          let mut low := zero
          for b in [false,true] do
            let mut next := #[]
            let mut impossible := false
            for f in p.factors do
              let cost := if f.vars.contains p.pivot then 10*f.cells.size else 1
              guard (cost ≤ left)
              left := left-cost
              let g := slice f p.pivot b
              if g.cells.all (·.full == 0) then
                impossible := true
                break
              next := next.push g
            let mut ans := zero
            if !impossible then
              let (a,t) ← residual cfg rank vars next left d (inherited+rest.size)
              left := t
              ans := product (literal cfg p.pivot b) a
            if !b then low := ans
            else scalar := product scalar (branches (inProj cfg.shown p.pivot) low ans)
          if scalar.full == 0 then return (zero,left)
        return (scalar,left)
  return (scalar,left)

/-- Extended table route. Keep run's strict width contract independent. -/
def extended (i : Input) (fuel : Nat) : Option Answer := do
  let work := inputWork i+i.vars
  guard (i.vars ≤ 200000 && i.cnf.length ≤ 500000 && work < fuel)
  guard (i.cnf.foldl (fun n c => n+c.length) 0 ≤ 2000000)
  guard ((i.proj.getD []).all fun v => 0 < v && v ≤ i.vars)
  let rows ← normalize i
  if rows.any List.isEmpty then return ⟨0,0,.zero,1⟩
  let (expanded,cfg,rs) ← encode i rows
  let order ← Order.eliminate expanded.vars rs (fuel-work)
  let (rank,seq) ← sequence expanded cfg order
  let (bs,_,left) ← makeBuckets expanded rank (groupRows rank rs) order.left
  let factors := bs.foldl (fun a bucket => bucket.foldl Array.push a) #[]
  let (a,_) ← residual cfg rank seq factors left 512 0
  match i.weights with
  | none => return ⟨a.full,a.visible,a.mass,1⟩
  | some w => return ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
end Direct.Tables
