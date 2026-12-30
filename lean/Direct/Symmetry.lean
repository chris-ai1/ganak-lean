-- SPDX-License-Identifier: MIT
import Direct.Search
import Direct.Input

/- Signed comparison orbits, after direct_count/labels/comparisons.hpp.
Literal 2*v is positive, 2*v+1 negative (zero-based variables).
All certificates are checked at runtime. The original normalized clauses
remain in the search, even if some comparisons have no usable symmetry. -/
namespace Direct.Symmetry
open Lean Certify Search

structure Trace where
  classes : Nat
  signs : Nat
  swaps : Nat
  nodes : Nat
  representatives : Nat
  used : Nat
deriving Repr

abbrev Pair := Nat × Nat
abbrev Group := List Pair
abbrev Graph := HashMap Pair Group
abbrev Formula := HashMap (List Nat) Unit

def rev (a : Nat) := a ^^^ 1
def pair (a b : Nat) : Pair := (min a b,max a b)
def opposite (p : Pair) : Pair := (rev p.1,rev p.2)
def key (xs : List Nat) := (xs.toArray.qsort (· < ·)).toList

def link (g : Graph) (p q : Pair) : Graph :=
  (g.insert p (q :: g.getD p [])).insert q (p :: g.getD q [])

/-- A complementary pair forbids both all-true and all-false.
For each bipartition it forbids opposite strict scores of the left
pair and the negated right pair, where score(a,b) = [a]+[b]-1. -/
def decode (rs : Rows) : Option (Formula × Graph) := do
  let mut f : Formula := {}
  for c in rs do
    guard (c.length == 4 || c.length == 2 || c.length == 1)
    let xs := c.map fun x => 2*(x.natAbs-1) + if x > 0 then 0 else 1
    f := f.insert (key xs) ()
  let mut graph : Graph := {}
  for (xs,_) in f.toList do
    let [a,b,c,d] := xs | continue
    -- Distinct variables ensure complementing preserves sorted order.
    guard (f.contains (xs.map rev))
    if a%2 == 1 then continue
    for (x,y,z) in [(b,c,d),(c,b,d),(d,b,c)] do
      let p := pair a x
      let q := pair y z
      graph := link (link graph p (opposite q)) (opposite p) q
  guard (!graph.isEmpty)
  return (f,graph)

/-- Deduplication before graph construction makes the degrees exact.
A path alone is insufficient because a tie can separate opposite signs. -/
def cliques (g : Graph) : Array Group := Id.run do
  let mut seen : HashMap Pair Unit := {}
  let mut groups := #[]
  for (root,_) in g.toList do
    if seen.contains root then continue
    let mut todo := [root]
    seen := seen.insert root ()
    let mut members := []
    let mut degree := 0
    let mut first := root.1
    for _ in [:g.size] do
      let p :: ps := todo | break
      todo := ps
      members := p :: members
      first := min first p.1
      let ns := g.getD p []
      degree := degree+ns.length
      for q in ns do
        if seen.contains q then continue
        seen := seen.insert q ()
        todo := q :: todo
    -- Keep one orientation. A disjoint class has a unique first variable.
    if first%2 == 0 && degree == members.length*(members.length-1) then
      groups := groups.push members
  return groups.qsort (fun a b => a.length > b.length)

structure Mirror where
  pairs : Group
  move : Array Nat
  coeff : Array Int

/-- Only disjoint pairs define this involution. Check clause membership
directly, including short clauses. An injection on the finite set of
clauses is onto. A tie fixes the assignment pointwise. -/
def certify (n : Nat) (f : Formula) (ps : Group) : Option Mirror := do
  let mut move := (List.range (2*n)).toArray
  let mut coeff := Array.replicate (2*n) (0 : Int)
  for (a,b) in ps do
    guard (move[a]! == a && move[b]! == b)
    move := (((move.set! a (rev b)).set! b (rev a)).set! (rev a) b).set! (rev b) a
    for x in [a,b] do coeff := (coeff.set! x 1).set! (rev x) (-1)
  for (xs,_) in f.toList do
    guard (f.contains (key (xs.map fun x => move[x]!)))
  return ⟨ps,move,coeff⟩

def Mirror.flip (m : Mirror) : Mirror :=
  { m with pairs := m.pairs.map opposite, coeff := m.coeff.map (-·) }

def image (m h : Mirror) := m.move.map fun x => h.coeff[x]!

/-- For adjacent differences d and e, swapping across d sends e to
e+d. Non-neighbor differences must stay fixed. Test both actions. -/
def compatible (a b : Mirror) (near : Bool) : Bool := Id.run do
  for v in [:a.move.size] do
    if a.coeff[b.move[v]!]! != a.coeff[v]! + (if near then b.coeff[v]! else 0) ||
       b.coeff[a.move[v]!]! != b.coeff[v]! + (if near then a.coeff[v]! else 0) then
      return false
  return true

structure Plan where
  signs : List Mirror
  chain : List Mirror

/-- Reserve the longest greedy swap chain first. Each additional sign
reflection fixes earlier sign scores, and each chain generator fixes
all retained signs. Thus the product of strict-sign weights survives
sorting. Candidate and chain limits affect compression only. -/
def discover (n : Nat) (f : Formula) (groups : Array Group) (budget work : Nat) :
    Option (Plan × Nat) := do
  let mut left := budget
  let mut mirrors := []
  for ps in groups[:min 160 groups.size] do
    let cost := work + 4*n
    if cost > left/2 then break
    left := left-cost
    if let some m := certify n f ps then mirrors := m :: mirrors
  guard (!mirrors.isEmpty)
  mirrors := mirrors.reverse
  let candidates := mirrors.flatMap fun m => [m,m.flip]
  let mut best := []
  let limit := left/2
  for start in mirrors do
    let mut path := [start]
    for _ in [:14] do
      let cost := 4*n*path.length*candidates.length
      if cost+limit > left then break
      left := left-cost
      let h :: tail := path | break
      let some m := candidates.find? (fun m =>
        compatible h m true && tail.all (fun t => compatible t m false)) | break
      path := m :: path
    if path.length > 1 && path.length > best.length then best := path
    if best.length == 15 then break
  let mut signs : List Mirror := []
  for m in mirrors do
    let cost := 4*n*(signs.length+best.length)
    if cost > left/2 then break
    left := left-cost
    if signs.all (fun h => image m h == h.coeff) &&
       best.all (fun h => image h m == m.coeff) then signs := m :: signs
  return (⟨signs,best⟩,left)

def strict (bits : Nat) (m : Mirror) :=
  m.pairs.any fun (a,b) => bits.testBit a && bits.testBit b

/-- Strict signs have two preimages. For a sorted chain of k keys,
restore k! divided by the product of the tied-run factorials. -/
def multiplicity (plan : Plan) (bits : Nat) : Nat := Id.run do
  let mut ways := 1
  for h in plan.signs do
    if strict bits h then ways := ways*2
  let mut k := 1
  let mut run := 1
  for h in plan.chain do
    k := k+1
    run := if strict bits h then 1 else run+1
    ways := ways*k/run
  return ways

structure Index where
  force : Array Nat
  forbidden : Array (List Nat)
  active : Nat
  free : Nat

def imply (f : Array Nat) (a b : Nat) :=
  (f.modify (rev a) (· ||| 2^b)).modify (rev b) (· ||| 2^a)

/-- Nonnegative class scores are equivalent to one binary disjunction
per pair. Close all binary implications before branching. Each four-row
is indexed by every literal that could complete its forbidden pattern. -/
def index (n : Nat) (f : Formula) (plan : Plan) : Index := Id.run do
  let mut force := (List.range (2*n)).toArray.map (fun x => (2 : Nat)^x)
  let mut forbidden : Array (List Nat) := Array.replicate (2*n) []
  let mut active := 0
  for (xs,_) in f.toList do
    for a in xs do active := active ||| 2^(a/2)
    match xs with
    | [a] => force := imply force a a
    | [a,b] => force := imply force a b
    | _ =>
      let mask := xs.foldl (fun m a => m ||| 2^(rev a)) 0
      for a in xs do forbidden := forbidden.modify (rev a) (mask :: ·)
  for m in plan.signs ++ plan.chain do
    for (a,b) in m.pairs do force := imply force a b
  let mut free := 0
  for a in [:2*n] do
    if !active.testBit (a/2) then
      if a%2 == 0 then free := free+1
      continue
    let row := force[a]!
    for b in [:2*n] do
      if force[b]!.testBit a then force := force.modify b (· ||| row)
  return ⟨force,forbidden,active,free⟩

/-- Add one implication closure to a consistent partial assignment.
Inspect only newly set literal bits. -/
def extend (idx : Index) (bits remaining a left words : Nat) :
    Option (Option (Nat × Nat) × Nat) := do
  let next := bits ||| idx.force[a]!
  let mut fresh := next ^^^ bits
  let mut vars := remaining
  let mut fuel := left
  for _ in [:idx.force.size] do
    if fresh == 0 then break
    let x := fresh.log2
    let masks := idx.forbidden[x]!
    let cost := words*(1+masks.length)
    guard (cost ≤ fuel)
    fuel := fuel-cost
    if next.testBit (rev x) || masks.any (fun m => next &&& m == m) then
      return (none,fuel)
    vars := vars ^^^ 2^(x/2)
    fresh := fresh ^^^ 2^x
  return (some (next,vars),fuel)

def runTrace (i : Input) (fuel : Nat) : Option (Answer × Trace) := do
  let n := i.vars
  guard (4 ≤ n && n ≤ 512 && i.weights.isNone)
  let work := inputWork i+1
  let words := 1+n/32
  let initial := 32*work + 4*n*n*(words+2)
  guard (initial < fuel && work ≤ 2000000)
  let shown := i.shown
  guard ((List.range n).all fun j => inProj shown (j+1))
  let (f,graph) ← decode (← normalize i)
  let groups := cliques graph
  let (plan,left) ← discover n f groups (fuel-initial) (8*work)
  let idx := index n f plan
  let leafCost := (plan.signs ++ plan.chain).foldl (fun s m => s+m.pairs.length+1) 1
  let mut todo := [(0,idx.active)]
  let mut budget := left
  let mut total := 0
  let mut nodes := 0
  let mut reps := 0
  for _ in [:left+1] do
    let (bits,vars) :: rest := todo | break
    todo := rest
    nodes := nodes+1
    guard (words ≤ budget)
    budget := budget-words
    if vars == 0 then
      guard (leafCost ≤ budget)
      budget := budget-leafCost
      total := total+multiplicity plan bits
      reps := reps+1
      continue
    let v := 2*vars.log2
    for a in [v,v+1] do
      let (child,b) ← extend idx bits vars a budget words
      budget := b
      if let some state := child then todo := state :: todo
  guard todo.isEmpty
  let z := total*2^idx.free
  return (⟨z,z,⟨z,0⟩,1⟩,⟨groups.size,plan.signs.length,plan.chain.length,nodes,reps,fuel-budget⟩)

def run (i : Input) (fuel : Nat) : Option Answer :=
  (runTrace i fuel).map Prod.fst

end Direct.Symmetry
