-- SPDX-License-Identifier: MIT
import Direct.Join
import Direct.Finite

namespace Direct.DomainDP
open Lean Certify Search Finite

/-- Equal closed neighborhoods imply a clique. If all edges forbid
equality and the lists coincide, permutations of the clique act freely.
Enforce one increasing chain, then restore the factorial outside the DP. -/
def orderTwins (p : Problem) : Problem × Nat := Id.run do
  if p.colors == 0 then return (p,1)
  let mut classes : HashMap (Nat × Nat) (List Nat) := {}
  for a in [:p.allowed.size] do
    let mask := p.edges[a]!.foldl (fun m e => m ||| 2^e.1) (2^a)
    let key := (mask,p.allowed[a]!)
    classes := classes.insert key (a :: classes.getD key [])
  let mut edges := p.edges
  let mut scale := 1
  for (_,vs) in classes.toList do
    let mut last := none
    let mut size := 0
    for v in vs do
      size := size+1
      scale := scale*size
      if let some u := last then
        let up := (Array.range p.colors).map fun j => full (j+1)
        let down := (Array.range p.colors).map fun j => full p.colors ^^^ full j
        edges := edges.modify u (fun es => es.map fun (b,r) => (b,if b == v then up else r))
        edges := edges.modify v (fun es => es.map fun (b,r) => (b,if b == u then down else r))
      last := some v
  return ({ p with edges, colors := 0 },scale)

/-- A live value of b is unsupported precisely when every remaining
value of a forbids it. A domain can shrink at most 64 times. -/
def propagate (p : Problem) (fuel : Nat) : Option (Array Nat × Nat × Nat) := do
  let n := p.allowed.size
  let mut masks := p.allowed
  let mut queue := Array.range n
  let mut queued := Array.replicate n true
  let mut left := fuel
  let mut removed := 0
  for pos in [:65*n] do
    if pos == queue.size then break
    let a := queue[pos]!
    queued := queued.set! a false
    for (b,rows) in p.edges[a]! do
      guard (rows.size+1 ≤ left)
      left := left-rows.size-1
      let mut bad := masks[b]!
      for j in [:rows.size] do
        if masks[a]!.testBit j then bad := bad &&& rows[j]!
        if bad == 0 then break
      if bad == 0 then continue
      removed := removed+bits bad
      masks := masks.set! b (masks[b]! ^^^ bad)
      if masks[b]! == 0 then return (masks,left,removed)
      if !queued[b]! then
        queued := queued.set! b true
        queue := queue.push b
  return (masks,left,removed)

def labels (mask : Nat) := (Array.range 64).filter fun j => mask.testBit j

/-- Translate binary constraints into rectangular tables, fastest axis
first. Dropping universal edges before min-fill can split a component. -/
def solve (p : Problem) (ms : Array Nat) : Join.M Nat := do
  let values := ms.map labels
  let n := values.size
  let dims := #[0] ++ values.map Array.size
  let mut factors := #[]
  let mut graph := []
  for a in [:n] do
    for (b,row) in p.edges[a]! do
      if b ≤ a then continue
      Join.charge (1+values[a]!.size*values[b]!.size)
      let mut table := #[]
      for y in values[b]! do
        for x in values[a]! do
          table := table.push (if row[x]!.testBit y then 0 else 1)
      if !table.contains 0 then continue
      let id ← Join.intern table
      factors := factors.push (Join.Factor.mk #[a+1,b+1] id)
      graph := [Int.ofNat (a+1),Int.ofNat (b+1)] :: graph
  let some order := Order.eliminate n graph (← get).left | failure
  modify fun s => { s with left := order.left }
  let some (rank,seq) := Tables.sequence { vars := n, cnf := [] } ⟨none,none⟩ order | failure
  Join.evaluate dims rank seq factors

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.weights.isNone && i.vars ≤ 32768 && i.vars+inputWork i < fuel)
  let shown := i.shown
  for v in [1:i.vars+1] do guard (inProj shown v)
  let rs ← normalize i
  guard (rs.length ≤ 1000000 && rs.all (fun c => c.length ≤ 128))
  let cost := 1+i.vars + 4*volume rs + rs.foldl (fun z c => z+c.length*c.length) 0
  guard (cost < fuel)
  let g ← layout i.vars rs
  let bill := cost + volume rs * (1+g.widths.foldl max 0)
  guard (bill < fuel)
  let problem ← liftRows i.vars rs g
  let work := 65*problem.allowed.size + problem.edges.foldl (fun z es => z+es.length) 0
  guard (bill+work < fuel)
  let (p,scale) := orderTwins problem
  let (m,left,removed) ← propagate p (fuel-bill-work)
  let stats := s!"domains {m.size} pruned {removed} permutations {scale}"
  if m.contains 0 then return (⟨0,0,.zero,1⟩,stats ++ " contradiction 1")
  let (z,s) ← (solve p m).run { left }
  let total := z*scale*2^p.free
  return (⟨total,total,⟨total,0⟩,1⟩,stats ++ " " ++ Join.describe s ++ s!" used {fuel-s.left}")

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst
end Direct.DomainDP
