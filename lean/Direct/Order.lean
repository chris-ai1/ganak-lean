-- SPDX-License-Identifier: MIT
import Direct.Search
import Lean.Data.RBMap

/- Deterministic bounded min-fill tree decomposition and path layering.
The plans only advise branching. When a budget is exceeded, the caller
can always carry on with the original component. -/
namespace Direct.Order
open Lean
abbrev Adj := HashMap Nat Unit
abbrev Graph := Array Adj

def graph (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option (Graph × Nat) := do
  guard (n ≤ 2000000 && n < fuel)
  let mut left := fuel-n
  let mut adj : Graph := Array.replicate (n+1) {}
  for row in rows do
    let size := row.length
    guard (size ≤ 65 && size*size+1 ≤ left)
    left := left-(size*size+1)
    for x in row do
      let v := x.natAbs
      guard (0 < v && v ≤ n)
      let mut a := adj[v]!
      for y in row do
        if v != y.natAbs then a := a.insert y.natAbs ()
      adj := adj.set! v a
  return (adj,left)

def neighbors (a : Adj) : Array Nat := a.fold (fun vs v _ => vs.push v) #[]

/-- Count unordered missing edges of the current open neighborhood. -/
def fill (adj : Graph) (v : Nat) : Nat := Id.run do
  let ns := neighbors adj[v]!
  let mut cost := 0
  for i in [:ns.size] do
    let a := adj[ns[i]!]!
    for j in [:i] do
      if !a.contains ns[j]! then cost := cost+1
  return cost

abbrev Priority := Nat × Nat × Nat
def priorityCmp (a b : Priority) : Ordering :=
  if a.1 != b.1 then compare a.1 b.1
  else if a.2.1 != b.2.1 then compare a.2.1 b.2.1
  else compare a.2.2 b.2.2

abbrev Queue := RBMap Priority Nat priorityCmp

private def priority (adj : Graph) (v : Nat) : Priority :=
  let d := adj[v]!.size
  (if d > 64 then 10000000 else fill adj v,d,v)

structure Elimination where
  order : Array Nat
  bags : Array (Array Nat)
  width : Nat
  left : Nat
deriving Inhabited

def eliminate (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option Elimination := do
  let (g,remaining) ← graph n rows fuel
  let mut adj := g
  let mut left := remaining
  let mut queue : Queue := {}
  let mut keys := Array.replicate (n+1) ((0,0,0) : Priority)
  let mut bags := Array.replicate (n+1) (#[] : Array Nat)
  let mut order := #[]
  let mut width := 0
  for v in [1:n+1] do
    let d := adj[v]!.size
    if d == 0 then continue
    let charge := if d > 64 then 1 else d*d+1
    guard (charge ≤ left)
    left := left-charge
    let k := priority adj v
    queue := queue.insert k v
    keys := keys.set! v k
  for _ in [:n] do
    let some (k,v) := queue.min | break
    queue := queue.erase k
    let ns := neighbors adj[v]!
    guard (ns.size ≤ 64 && ns.size*ns.size+1 ≤ left)
    left := left-(ns.size*ns.size+1)
    width := max width ns.size
    bags := bags.set! v ns
    order := order.push v
    let mut dirty : Adj := {}
    for u in ns do
      dirty := dirty.insert u ()
      adj := adj.modify u (·.erase v)
    adj := adj.set! v {}
    for i in [:ns.size] do
      let a := ns[i]!
      for j in [:i] do
        let b := ns[j]!
        if adj[a]!.contains b then continue
        -- A newly filled edge also changes the fill score of vertices
        -- outside this bag when both endpoints were their neighbors.
        let (x,y) := if adj[a]!.size < adj[b]!.size then (a,b) else (b,a)
        guard (adj[x]!.size ≤ left)
        left := left-adj[x]!.size
        for z in neighbors adj[x]! do
          if adj[y]!.contains z then dirty := dirty.insert z ()
        adj := adj.modify a (·.insert b ())
        adj := adj.modify b (·.insert a ())
    for u in neighbors dirty do
      let d := adj[u]!.size
      let charge := if d > 64 then 1 else d*d+1
      guard (charge ≤ left)
      left := left-charge
      let next := priority adj u
      queue := (queue.erase keys[u]!).insert next u
      keys := keys.set! u next
  return ⟨order,bags,width,left⟩

structure Plan where
  ranks : Array Nat
  width : Nat
  nodes : Nat
  largest : Nat
deriving Inhabited

/-- Connect each bag to its earliest later neighbor. Reroot every
component at its centroid. Score a coordinate at the first bag that
mentions it on a traversal outward from the separator. -/
def decompose (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option Plan := do
  let e ← eliminate n rows fuel
  let m := e.order.size
  guard (m > 0 && 5*m ≤ e.left)
  let mut pos := Array.replicate (n+1) m
  for i in [:m] do pos := pos.set! e.order[i]! i
  let mut parent := Array.replicate (n+1) 0
  let mut links := Array.replicate (n+1) (#[] : Array Nat)
  let mut sizes := Array.replicate (n+1) 1
  let mut biggest := Array.replicate (n+1) 0
  for v in e.order do
    let mut p := 0
    for u in e.bags[v]! do
      if pos[u]! < pos[p]! then p := u
    if p == 0 then continue
    parent := parent.set! v p
    links := links.modify v (·.push p)
    links := links.modify p (·.push v)
    sizes := sizes.modify p (· + sizes[v]!)
    biggest := biggest.modify p (max sizes[v]!)
  let mut root := Array.replicate (n+1) 0
  let mut center := Array.replicate (n+1) 0
  let mut score := Array.replicate (n+1) (m+1)
  let mut roots := #[]
  for v in e.order.reverse do
    let r := if parent[v]! == 0 then v else root[parent[v]!]!
    if v == r then roots := roots.push r
    root := root.set! v r
    let s := max biggest[v]! (sizes[r]!-sizes[v]!)
    if s < score[r]! then
      center := center.set! r v
      score := score.set! r s
  let mut marks := Array.replicate (n+1) false
  let mut ranks := Array.replicate (n+1) 0
  let mut largest := 0
  for r in roots do
    largest := max largest score[r]!
    let mut queue := #[(center[r]!,0)]
    marks := marks.set! center[r]! true
    for j in [:sizes[r]!] do
      let (v,d) := queue[j]!
      let rank := 1024*(m+1-d)
      for u in e.bags[v]!.push v do
        if ranks[u]! == 0 then ranks := ranks.set! u rank
      for u in links[v]! do
        if !marks[u]! then
          marks := marks.set! u true
          queue := queue.push (u,d+1)
  return ⟨ranks,e.width,m,largest⟩

def plan (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option (Array Nat) := do
  return (← decompose n rows fuel).ranks

/-- Fixed point version of Counter's exp(1.1*nodes/width)/1000 with
[7,60] clamps, centroid split adjustment and flat-width rejection. -/
def weight (p : Plan) : Nat := Id.run do
  if p.nodes == 0 || p.width*2 ≥ p.nodes then return 0
  let scale := 1000000000
  let x := scale*11*p.nodes/(10*max 1 p.width)
  let mut w := 60
  if p.width != 0 && x ≤ 20*scale then
    let mut y := scale+x/65536
    for _ in [:16] do y := y*y/scale
    w := max 7 (min 60 (y/(scale*1000)))
  return max 1 (2*w*(p.nodes-p.largest)/p.nodes)

def adaptive (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option (Array Nat × Nat) := do
  let p ← decompose n rows fuel
  return (p.ranks,weight p)

def bfs (g : Graph) (start : Nat) : Array Nat × Array Nat := Id.run do
  let mut dist := (Array.replicate g.size g.size).set! start 0
  let mut queue := #[start]
  for i in [:g.size] do
    if i ≥ queue.size then break
    let v := queue[i]!
    for u in neighbors g[v]! do
      if dist[u]! == g.size then
        dist := dist.set! u (dist[v]!+1)
        queue := queue.push u
  return (queue,dist)

/-- Narrow graphs can be searched layer by layer from a peripheral
vertex. Two BFS sweeps avoid depending on the input numbering. -/
def frontier (n : Nat) (rows : Search.Rows) (fuel : Nat) : Option (Array Nat) := do
  let (g,left) ← graph n rows fuel
  let inc := Search.incidence rows
  let some (v,_) := inc.toList.head? | none
  guard (2*(n+g.foldl (fun w a => w+a.size) 0) ≤ left)
  let (first,_) := bfs g v
  guard (first.size == inc.size)
  let (queue,dist) := bfs g first[first.size-1]!
  let mut ranks := Array.replicate (n+1) 0
  let mut layer := 0
  let mut count := 0
  for u in queue do
    if dist[u]! != layer then
      layer := dist[u]!
      count := 0
    count := count+1
    guard (count ≤ 64)
    ranks := ranks.set! u (1024*(n+1-layer))
  return ranks

end Direct.Order

