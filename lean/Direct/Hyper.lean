-- SPDX-License-Identifier: MIT
import Direct.Score

/- Counter::hyper_cut with a local deterministic partitioner. Instead
of a KaHyPar dependency, score all balanced prefixes of a hypergraph
BFS order. Only branch scores are exported. -/
namespace Direct.Hyper
open Certify Lean

structure Config where
  dual : Bool := true
  maxDepth : Nat := 2
  minClauses : Nat := 30
  imbalance : Nat := 10
  maxNet : Nat := 2000
  flatPct : Nat := 20
  pinBudget : Nat := 20000000
  sqBudget : Nat := 100000000
  nonIndWeight : Nat := 1
deriving Repr, Inhabited

structure Net where
  pins : Array Nat
  weight : Nat := 1
  variableId : Nat := 0
deriving Inhabited

structure Cut where
  side : Array Bool
  cost : Nat
  left : Nat
deriving Inhabited

/-- Two incidence sweeps select a peripheral vertex and visit neighbors
without constructing quadratic cliques for the large hyperedges. -/
def bfs (vertices : Nat) (nets : Array Net) (inc : Array (Array Nat)) (start : Nat) :
    Array Nat := Id.run do
  let mut seen := Array.replicate vertices false
  let mut used := Array.replicate nets.size false
  let mut queue := #[]
  for k in [:vertices] do
    let seed := (k+start)%vertices
    if seen[seed]! then continue
    seen := seen.set! seed true
    let first := queue.size
    queue := queue.push seed
    for j in [first:vertices] do
      if j ≥ queue.size then break
      for id in inc[queue[j]!]! do
        if used[id]! then continue
        used := used.set! id true
        for u in nets[id]!.pins do
          if !seen[u]! then
            seen := seen.set! u true
            queue := queue.push u
  return queue

def partition (vertices : Nat) (nets : Array Net) (imbalance : Nat := 10) :
    Option Cut := do
  guard (vertices ≥ 2 && !nets.isEmpty)
  let mut inc := Array.replicate vertices (#[] : Array Nat)
  for i in [:nets.size] do
    for u in nets[i]!.pins do
      guard (u < vertices)
      inc := inc.modify u (·.push i)
  let initial := bfs vertices nets inc 0
  let order := bfs vertices nets inc initial[vertices-1]!
  let mut touched := Array.replicate nets.size 0
  let mut cost := 0
  let mut best := 0
  let mut low := 0
  let lower := max 1 (vertices*(100-min imbalance 99)/200)
  for i in [:vertices-1] do
    for id in inc[order[i]!]! do
      let net := nets[id]!
      if touched[id]! == 0 then cost := cost+net.weight
      touched := touched.modify id (·+1)
      if touched[id]! == net.pins.size then cost := cost-net.weight
    let k := i+1
    if k < lower || vertices-k < lower then continue
    if best == 0 || cost < low ||
        (cost == low && min k (vertices-k) > min best (vertices-best)) then
      best := k
      low := cost
  guard (best != 0)
  let mut side := Array.replicate vertices false
  for i in [:best] do side := side.set! order[i]! true
  return ⟨side,low,best⟩

structure Result where
  ranks : Array Nat
  pins : Nat
  squares : Nat
  cuts : Nat
  calls : Nat
deriving Inhabited, Repr

def analyze (n : Nat) (rows : Search.Rows) (fuel : Nat)
    (shown : Option (Array Bool) := none) (cfg : Config := {}) : Option Result := do
  guard (n ≤ 2000000 && n+Search.volume rows ≤ fuel && cfg.maxDepth ≤ 16)
  let mut left := fuel-n
  let mut pins := 0
  let mut squares := 0
  let mut calls := 0
  let mut cuts := 0
  let mut marks := Array.replicate (n+1) 0
  let mut maxLevel := 0
  let mut todo := #[((rows.foldl Array.push #[]),0)]
  for index in [:2^cfg.maxDepth] do
    if index ≥ todo.size then break
    let (rs,depth) := todo[index]!
    if rs.size < cfg.minClauses || depth ≥ cfg.maxDepth then continue
    let work := rs.foldl (fun w row => w+row.length+1) 0
    guard (work*4 ≤ left)
    left := left-work*4
    let mut ids : HashMap Nat Nat := {}
    let mut vs := #[]
    let mut cols := #[]
    let mut lines := #[]
    for j in [:rs.size] do
      let mut line := #[]
      for x in rs[j]! do
        let v := x.natAbs
        guard (0 < v && v ≤ n)
        if marks[v]! != 0 then continue
        if !ids.contains v then
          ids := ids.insert v vs.size
          vs := vs.push v
          cols := cols.push (#[] : Array Nat)
        let k := ids.getD v 0
        cols := cols.modify k (·.push j)
        line := line.push k
      lines := lines.push line
    let incidence := if cfg.dual then lines else cols
    let mut nets := #[]
    let mut big := 0
    for j in [:incidence.size] do
      let xs := incidence[j]!
      if xs.size < 2 then continue
      if xs.size > cfg.maxNet then
        big := big+1
        if !cfg.dual then
          marks := marks.set! vs[j]! (depth+1)
          cuts := cuts+1
          maxLevel := max maxLevel (depth+1)
        continue
      let v := if cfg.dual then 0 else vs[j]!
      let w := if cfg.dual || inProj shown v then 1 else cfg.nonIndWeight
      nets := nets.push (⟨xs,w,v⟩ : Net)
      pins := pins+xs.size
      squares := squares+xs.size*xs.size
    guard (pins ≤ cfg.pinBudget && squares ≤ cfg.sqBudget)
    let vertices := if cfg.dual then vs.size else rs.size
    let some cut := partition vertices nets cfg.imbalance | continue
    calls := calls+1
    let mut l : HashMap Nat Unit := {}
    let mut r : HashMap Nat Unit := {}
    for net in nets do
      let side := cut.side[net.pins[0]!]!
      if !net.pins.any (fun k => cut.side[k]! != side) then continue
      if cfg.dual then
        for k in net.pins do
          if cut.side[k]! then l := l.insert vs[k]! ()
          else r := r.insert vs[k]! ()
      else l := l.insert net.variableId ()
    let sep := if cfg.dual && r.size < l.size then r else l
    if depth == 0 && cfg.flatPct > 0 then
      guard ((sep.size+big)*100 < cfg.flatPct*(nets.size+big))
    for (v,_) in sep.toList do marks := marks.set! v (depth+1)
    cuts := cuts+sep.size
    if sep.size > 0 then maxLevel := max maxLevel (depth+1)
    if depth+1 ≥ cfg.maxDepth then continue
    let mut a := #[]
    let mut b := #[]
    for j in [:rs.size] do
      let mut k := j
      if cfg.dual then
        let some t := lines[j]!.find? (fun v => marks[vs[v]!]! == 0) | continue
        k := t
      if cut.side[k]! then a := a.push rs[j]!
      else b := b.push rs[j]!
    if !a.isEmpty && !b.isEmpty then todo := (todo.push (a,depth+1)).push (b,depth+1)
  guard (cuts > 0)
  let ranks := marks.map fun d => if d == 0 then 0 else 50*(maxLevel+1-d)/maxLevel
  return ⟨ranks,pins,squares,cuts,calls⟩

def plan (n : Nat) (rows : Search.Rows) (fuel : Nat)
    (shown : Option (Array Bool) := none) (cfg : Config := {}) : Option (Array Nat) := do
  return (← analyze n rows fuel shown cfg).ranks

def scoring (n : Nat) (rows : Search.Rows) (fuel : Nat)
    (shown : Option (Array Bool)) (base : Score.Config := {}) (cfg : Config := {}) :
    Option Score.Config := do
  let rs ← plan n rows fuel shown cfg
  return { base with hcWeight := 200, hcscore := rs }

end Direct.Hyper

