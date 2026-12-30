-- SPDX-License-Identifier: MIT
import Direct.Search

namespace Direct.Finite
open Lean Certify Search

/-- Each cell maps one original variable to its domain and the set of
labels on which it is true. Unused variables have no domain. -/
structure Layout where
  cells : HashMap Nat (Nat × Nat) := {}
  widths : Array Nat := #[]

def full (k : Nat) := 2^k - 1

def layout (n : Nat) (rs : Rows) : Option Layout := do
  let mut excluded : HashMap (Int × Int) Unit := {}
  let mut occurs : HashMap Nat (List Nat) := {}
  let mut index := 0
  for c in rs do
    if let [a,b] := c then
      excluded := (excluded.insert (-a,-b) ()).insert (-b,-a) ()
    let wide := c.length > 2
    for x in c do
      let vs := occurs.getD x.natAbs []
      occurs := occurs.insert x.natAbs (if wide then index :: vs else vs)
    index := index+1
  let mut g : Layout := {}
  -- A disjoint clause plus pairwise exclusions proves exactly one.
  -- Try larger scopes before binary equivalences.
  for c in rs.toArray.qsort (fun a b => a.length > b.length) do
    let k := c.length
    if k < 2 || k > 64 || c.any (fun x => g.cells.contains x.natAbs) then continue
    if !c.all (fun a => c.all (fun b => a == b || excluded.contains (a,b))) then continue
    let mut bit := 1
    for x in c do
      let mask := if x > 0 then bit else full k ^^^ bit
      g := { g with cells := g.cells.insert x.natAbs (g.widths.size,mask) }
      bit := bit*2
    g := { g with widths := g.widths.push k }
    guard (g.widths.size ≤ 255)
  -- A word stores all patterns. Matching wider-clause incidence is
  -- only a heuristic, so accidental matches cannot lose assignments.
  let mut words : HashMap (List Nat) (Array Nat) := {}
  for v in [1:n+1] do
    if g.cells.contains v then continue
    let some key := occurs.get? v | continue
    let key := if key.isEmpty then [index+v] else key
    let word := words.getD key #[]
    words := words.insert key (word.push v)
  for (_,vs) in words.toList do
    for start in [0:vs.size:6] do
      let len := min 6 (vs.size-start)
      let k := 2^len
      for j in [:len] do
        let mut mask := 0
        for l in [:k] do
          if l.testBit j then mask := mask + 2^l
        g := { g with cells := g.cells.insert vs[start+j]! (g.widths.size,mask) }
      g := { g with widths := g.widths.push k }
      guard (g.widths.size ≤ 255)
  return g

abbrev Tables := HashMap (Nat × Nat) (Array Nat)
structure Problem where
  allowed : Array Nat
  edges : Array (List (Nat × Array Nat))
  free : Nat
  colors : Nat
deriving Inhabited

def forbid (t : Tables) (a b k xs ys : Nat) : Tables := Id.run do
  if xs == 0 || ys == 0 then return t
  let mut row := t.getD (a,b) (Array.replicate k 0)
  for j in [:k] do
    if xs.testBit j then row := row.set! j (row[j]! ||| ys)
  return t.insert (a,b) row

def link (t : Tables) (w : Array Nat) (a b xs ys : Nat) : Tables :=
  forbid (forbid t a b w[a]! xs ys) b a w[b]! ys xs

def liftRows (n : Nat) (rs : Rows) (g : Layout) : Option Problem := do
  let mut w := g.widths
  let mut masks := w.map full
  let mut t : Tables := {}
  for c in rs do
    let mut bad : HashMap Nat Nat := {}
    for x in c do
      let (a,yes) ← g.cells.get? x.natAbs
      let m := full w[a]!
      let falsifies := if x > 0 then m ^^^ yes else yes
      bad := bad.insert a (bad.getD a m &&& falsifies)
    let parts := bad.toList
    if parts.any (fun p => p.2 == 0) then continue
    match parts with
    | [] => return ⟨#[0],#[[]],0,0⟩
    | [(a,xs)] => masks := masks.set! a (masks[a]! &&& (full w[a]! ^^^ xs))
    | [(a,xs),(b,ys)] => t := link t w a b xs ys
    | _ =>
      -- Exactly one extension: helper label j witnesses that domain j
      -- satisfies its part and all earlier parts are false.
      let h := w.size
      let k := parts.length
      guard (k ≤ 64 && h < 255)
      w := w.push k
      masks := masks.push (full k)
      let mut j := 0
      for (a,xs) in parts do
        t := link t w h a (2^j) xs
        t := link t w h a (full k ^^^ full (j+1)) (full w[a]! ^^^ xs)
        j := j+1
    guard (t.size ≤ 65536)
  let mut edges := Array.replicate w.size []
  let mut colors := w.getD 0 0
  if !w.all (· == colors) then colors := 0
  for ((a,b),row) in t.toList do
    edges := edges.set! a ((b,row) :: edges[a]!)
    for j in [:colors] do
      if row[j]! != 2^j then
        colors := 0
        break
  return ⟨masks,edges,n-g.cells.size,colors⟩

/-- Transport a common palette along bijective forbidden matchings. A
nonidentity product around any cycle invalidates this reduction. Each
map sends global colors to local labels. Check all edges, including chords. -/
def align (p : Problem) (k : Nat) : Option Problem := do
  guard (k > 0)
  if p.colors > 0 then return p
  let n := p.allowed.size
  let mut maps : Array (Array Nat) := Array.replicate n #[]
  let mut allowed := p.allowed
  let mut edges := p.edges
  let identity := (Array.range k).map (fun j => 2^j)
  for root in [:n] do
    if !maps[root]!.isEmpty then continue
    maps := maps.set! root (Array.range k)
    let mut queue := #[root]
    for pos in [:n] do
      if pos == queue.size then break
      let a := queue[pos]!
      let perm := maps[a]!
      let mut mask := 0
      for j in [:k] do
        if allowed[a]!.testBit perm[j]! then mask := mask + 2^j
      allowed := allowed.set! a mask
      for (b,row) in p.edges[a]! do
        guard (row.size == k)
        let mut next := #[]
        let mut seen := 0
        for label in perm do
          let x := row[label]!
          guard (x > 0 && x &&& (x-1) == 0 && x &&& seen == 0 && x < 2^k)
          seen := seen ||| x
          next := next.push x.log2
        if maps[b]!.isEmpty then
          maps := maps.set! b next
          queue := queue.push b
        else guard (maps[b]! == next)
      edges := edges.set! a (p.edges[a]!.map fun e => (e.1,identity))
  return { p with allowed, edges, colors := k }

/-- A transposition preserves this residual problem if both colors
occur in exactly the same live lists. Branch once per such orbit. -/
def representatives (m : Array Nat) (choices : Nat) : List (Nat × Nat) := Id.run do
  let mut groups : HashMap Nat (Nat × Nat) := {}
  let mut todo := choices
  while todo > 0 do
    let j := todo.log2
    todo := todo - 2^j
    let mut signature := 0
    for a in [:m.size] do
      if m[a]!.testBit j then signature := signature + 2^a
    groups := groups.insert signature (j,(groups.getD signature (j,0)).2 + 1)
  return groups.toList.map Prod.snd

structure State where
  skipped : Nat := 0
  fuel : Nat
  cache : HashMap (Array Nat) Nat := {}
deriving Inhabited

/-- Canonicalize only when every directed edge forbids precisely equal
labels. Even with list restrictions the surviving columns can be renamed. -/
def keyFor (m : Array Nat) (k : Nat) : Array Nat := Id.run do
  if k == 0 then return m
  let mut cols := Array.replicate k 0
  for a in [:m.size] do
    for j in [:k] do
      if m[a]!.testBit j then cols := cols.set! j (cols[j]! + 2^a)
  return cols.qsort (· < ·)

def bits (m : Nat) : Nat := Id.run do
  let mut x := m
  let mut n := 0
  while x > 0 do
    n := n+1
    x := x &&& (x-1)
  return n

/-- Zero masks denote removed domains. Every transition checks for an
empty live domain before recursing. Split disconnected residual graphs;
otherwise branch on a minimum-size domain and propagate its incident rows. -/
partial def solve (p : Problem) (m : Array Nat) (s : State) : Option (Nat × State) := do
  let cost := 1+m.size*(1+2*p.colors)
  guard (cost ≤ s.fuel)
  let mut st := { s with fuel := s.fuel-cost }
  let key := keyFor m p.colors
  if let some z := st.cache.get? key then return (z,st)
  let mut pick := 0
  let mut best := 65
  let mut active := 0
  let mut clique := decide (p.colors > 0)
  let mut links := 0
  for a in [:m.size] do
    if m[a]! == 0 then continue
    let size := bits m[a]!
    if size < best || (size == best && p.edges[a]!.length > p.edges[pick]!.length) then
      pick := a
      best := size
    active := active+1
    links := links+p.edges[a]!.length
  guard (links ≤ st.fuel)
  st := { st with fuel := st.fuel-links }
  if active == 0 then return (1,st)
  let mut queue := #[pick]
  let mut component := (Array.replicate m.size 0).set! pick m[pick]!
  for j in [:active] do
    if j == queue.size then break
    let a := queue[j]!
    let mut degree := 0
    for (b,_) in p.edges[a]! do
      if m[b]! == 0 then continue
      degree := degree+1
      if component[b]! == 0 then
        component := component.set! b m[b]!
        queue := queue.push b
    if degree+1 != active || m[a]! != m[pick]! then clique := false
  let mut total := 0
  if queue.size < active then
    let (left,t) ← solve p component st
    if left == 0 then return (0,t)
    let mut rest := m
    for a in queue do rest := rest.set! a 0
    let (right,u) ← solve p rest t
    st := u
    total := left*right
  else if clique || active == 1 then
    total := 1
    for j in [:active] do total := total*(best-j)
  else
    let mut children : HashMap (Array Nat) Nat := {}
    let choices := m[pick]!
    let reps := if p.colors > 0 then representatives m choices else
      ((List.range (choices.log2+1)).filter (fun j => choices.testBit j)).map (fun j => (j,1))
    st := { st with skipped := st.skipped + (best-reps.length) }
    for (j,multiplicity) in reps do
      let charge := m.size+p.edges[pick]!.length+1
      guard (charge ≤ st.fuel)
      st := { st with fuel := st.fuel-charge }
      let mut child := m.set! pick 0
      let mut ok := true
      for (b,row) in p.edges[pick]! do
        if m[b]! == 0 then continue
        let reduced := m[b]! ^^^ (m[b]! &&& row[j]!)
        if reduced == 0 then
          ok := false
          break
        child := child.set! b reduced
      if ok then children := children.insert child (children.getD child 0 + multiplicity)
    for (child,mult) in children.toList do
      let (z,t) ← solve p child st
      total := total+mult*z
      st := t
  if st.cache.size*(max m.size p.colors+1) < 1000000 then
    st := { st with cache := st.cache.insert key total }
  return (total,st)

/-- Recognize disjoint nonempty sets. The signed row supports must
partition the active variables. Every binary clause must prohibit two
different rows from sharing a column, and every such pair must occur.
A column belongs to one row or stays unused. Exclude empty rows by
inclusion-exclusion, retaining the multiplicity of unused variables. -/
def pigeonholes (n : Nat) (rs : Rows) : Option Nat := do
  let mut cells : HashMap Int (Nat × Nat) := {}
  let mut k := 0
  let mut r := 0
  for c in rs do
    if c.length == 2 then continue
    if r == 0 then k := c.length
    guard (k ≥ 3 && c.length == k)
    let mut col := 0
    for x in c do
      guard (!cells.contains x && !cells.contains (-x))
      cells := cells.insert x (r,col)
      col := col+1
    r := r+1
  guard (r ≥ 2)
  let mut seen : HashMap (Int × Int) Unit := {}
  for c in rs do
    let [a,b] := c | continue
    let (u,x) ← cells.get? (-a)
    let (v,y) ← cells.get? (-b)
    guard (u != v && x == y)
    seen := seen.insert (min a b,max a b) ()
  guard (2*seen.size == k*r*(r-1))
  if r > k then return 0
  let mut choose := 1
  let mut sum : Int := 0
  for j in [:r+1] do
    let term := Int.ofNat (choose*(r+1-j)^k)
    sum := if j%2 == 0 then sum+term else sum-term
    choose := choose*(r-j)/(j+1)
  guard (sum ≥ 0)
  return sum.toNat*2^(n-cells.size)

def count (i : Input) (fuel : Nat) (onlyColors := false) : Option (Answer × Nat) := do
  guard (i.weights.isNone && i.vars ≤ 32768 && i.vars < fuel)
  let shown := i.shown
  for v in [1:i.vars+1] do guard (inProj shown v)
  let rs ← normalize i
  guard (rs.length ≤ 1000000 && rs.all (fun c => c.length ≤ 128))
  let cost := i.vars + 4*volume rs + rs.foldl (fun z c => z+c.length*c.length) 0
  guard (cost < fuel)
  if !onlyColors then
    if let some z := pigeonholes i.vars rs then return (⟨z,z,⟨z,0⟩,1⟩,0)
  let g ← layout i.vars rs
  let bill := cost + volume rs * (1+g.widths.foldl max 0)
  guard (bill < fuel)
  let p ← liftRows i.vars rs g
  let k := g.widths.getD 0 0
  let cost := if p.colors == 0 then k*(p.allowed.size + p.edges.foldl (fun n es => n+es.length) 0) else 0
  let aligned := if bill+cost < fuel && g.widths.size == p.allowed.size && g.widths.all (· == k)
    then align p k else none
  let p := aligned.getD p
  guard (!onlyColors || p.colors > 0)
  if p.allowed.contains 0 then return (⟨0,0,.zero,1⟩,0)
  let (result,st) ← solve p p.allowed { fuel := fuel-bill-(if bill+cost < fuel then cost else 0) }
  let z := result*2^p.free
  return (⟨z,z,⟨z,0⟩,1⟩,st.skipped)

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst
end Direct.Finite
