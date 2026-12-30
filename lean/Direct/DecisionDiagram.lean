-- SPDX-License-Identifier: MIT
import Direct.Order
import Direct.Input

/- Ordered binary decision diagram for counting. As in Counter::buddy_count
the cut is bounded and shown variables precede hidden ones. We construct
the layers directly from live clause obligations, without a BuDDy FFI.
A bit is reused only after the previous row's last variable. -/
namespace Direct.DecisionDiagram
open Lean Certify Search

structure Step where
  starts : Nat := 0
  ends : Nat := 0
  pos : Nat := 0
  neg : Nat := 0
deriving Inhabited

structure Plan where
  vars : Array Nat
  steps : Array Step
  width : Nat

def plan (n : Nat) (rows : Rows) (cfg : Config) (ranks : Array Nat)
    (limit : Nat) : Option Plan := do
  let mut vs := (Array.range n).map (·+1)
  if !ranks.isEmpty then
    vs := vs.qsort fun a b => ranks[a]! > ranks[b]! || (ranks[a]! == ranks[b]! && a < b)
  let vars := vs.filter (inProj cfg.shown) ++ vs.filter (fun v => !inProj cfg.shown v)
  let mut rank := Array.replicate (n+1) n
  for j in [:n] do rank := rank.set! vars[j]! j
  let mut groups : Array Rows := Array.replicate n []
  for c in rows do
    let j := c.foldl (fun j x => min j rank[x.natAbs]!) n
    guard (j < n)
    groups := groups.modify j (c :: ·)
  let mut steps := Array.replicate n ({} : Step)
  let mut free := []
  let mut width := 0
  for j in [:n] do
    for c in groups[j]! do
      let bit := free.headD (2^width)
      if free.isEmpty then
        width := width+1
        guard (width ≤ limit)
      else free := free.drop 1
      let mut last := j
      for x in c do
        let k := rank[x.natAbs]!
        last := max last k
        steps := steps.modify k fun s =>
          if x > 0 then {s with pos := s.pos ||| bit} else {s with neg := s.neg ||| bit}
      steps := steps.modify j (fun s => {s with starts := s.starts ||| bit})
      steps := steps.modify last (fun s => {s with ends := s.ends ||| bit})
    let mut ends := steps[j]!.ends
    for _ in [:width] do
      if ends == 0 then break
      let bit := 2^ends.log2
      free := bit :: free
      ends := ends-bit
  return ⟨vars,steps,width⟩

abbrev Layer := Array (Nat × Nat)
structure Graph where
  layers : Array Layer := #[]
  size : Nat := 0
  peak : Nat := 0

/-- Node zero in each layer rejects. Positive IDs refer to the next
layer's distinct sets of clauses still awaiting a satisfying literal. -/
def build (p : Plan) (budget : Nat) : Option Graph := do
  let mut graph : Graph := {}
  let mut states := #[0]
  let mut left := budget
  for s in p.steps do
    guard (states.size*6 ≤ left && graph.size+states.size ≤ 1000000)
    left := left-states.size*6
    let mut ids : HashMap Nat Nat := {}
    let mut next := #[]
    let mut layer := #[]
    for state in states do
      let need := state ||| s.starts
      let mut pair := (0,0)
      for hit in [s.neg,s.pos] do
        let rest := need ^^^ (need &&& hit)
        let mut id := 0
        if rest &&& s.ends == 0 then
          if let some k := ids.get? rest then id := k
          else
            guard (next.size < 131072)
            next := next.push rest
            id := next.size
            ids := ids.insert rest id
        pair := (pair.2,id)
      layer := layer.push pair
    graph := ⟨graph.layers.push layer,graph.size+states.size,max graph.peak states.size⟩
    states := next
  guard (states.isEmpty || states == #[0])
  return graph

def evaluate (cfg : Config) (p : Plan) (g : Graph) : Counts := Id.run do
  let mut vals := #[zero,one]
  for j in [:p.vars.size] do
    let k := p.vars.size-1-j
    let v := p.vars[k]!
    let a := literal cfg v false
    let b := literal cfg v true
    let mut cur := #[zero]
    for (lo,hi) in g.layers[k]! do
      let l := product a vals[lo]!
      let h := product b vals[hi]!
      cur := cur.push (branches (inProj cfg.shown v) l h)
    vals := cur
  return vals[1]!

def solve (i : Input) (fuel : Nat) (frontier := false) : Option (Answer × Nat × Nat × Nat) := do
  let cost := 8*i.vars+6*inputWork i+1
  guard (i.vars ≤ 200000 && cost < fuel)
  let rows ← normalize i
  if rows.any List.isEmpty then return (⟨0,0,.zero,1⟩,0,0,0)
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let quota := if frontier then (fuel-cost)/4 else 0
  let ranks := if frontier then (Order.frontier i.vars rows quota).getD #[] else #[]
  let p ← plan i.vars rows cfg ranks 128
  let g ← build p (fuel-cost-quota)
  let a := evaluate cfg p g
  let ans : Answer := match i.weights with
    | none => ⟨a.full,a.visible,a.mass,1⟩
    | some w => ⟨a.full,a.visible,w.scale*a.mass,w.total i.vars (inProj cfg.shown)⟩
  return (ans,p.width,g.size,g.peak)

def run (i : Input) (fuel : Nat) : Option Answer :=
  (solve i fuel).map Prod.fst
end Direct.DecisionDiagram
