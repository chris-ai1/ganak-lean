-- SPDX-License-Identifier: MIT
-- lake env lean --run TestDiagram.lean [random-inputs [first-seed] | --binary]
import Direct.Shared
import Direct.Read
import Direct.Batch

/- Exhaustive semantics for small decision diagrams. Bit i denotes the
complete assignment encoded by i. No part of the oracle consults the
solver's cache, optimizer, propagation queue or circuit evaluator. -/
open Direct Certify
namespace DiagramTests

def check (ok : Bool) (what : String) : IO Unit := do
  if !ok then throw (IO.userError what)

structure Domain where
  n : Nat
  all : Nat
  pos : Array Nat
  shown : List Nat

def domain (i : Input) : Domain :=
  let all := 2^(2^i.vars)-1
  let pos := (Array.range (i.vars+1)).map fun v =>
    let stride := 2^(2^(v-1))
    (all / (stride+1)) * stride
  let shown := ((List.range i.vars).map (·+1)).filter fun v => (i.proj.map (·.contains v)).getD true
  ⟨i.vars,all,pos,shown⟩

def Domain.mask (d : Domain) (x : Int) : Nat :=
  let b := d.pos[x.natAbs]!
  if x < 0 then d.all ^^^ b else b

def formula (d : Domain) (cnf : Cnf) : Nat :=
  cnf.foldl (fun acc c => acc &&& c.foldl (fun m l =>
    let b := d.pos[l.var]!
    m ||| (if l.pos then b else d.all ^^^ b)) 0) d.all

/-- Collapse both polarities of a hidden variable onto its false slice.
An overlap here would mean two witnesses for the same projection. -/
def project (d : Domain) (m : Nat) (unique : Bool) : IO Nat := do
  let mut out := m
  for v in [1:d.n+1] do
    if d.shown.contains v then continue
    let low := out &&& (d.all ^^^ d.pos[v]!)
    let high := (out &&& d.pos[v]!) >>> (2^(v-1))
    if unique then check (low &&& high == 0) "duplicate projected witness"
    out := low ||| high
  return out

structure Denotation where
  bits : Nat
  scope : Nat
deriving Inhabited

def attach (d : Domain) (base : Denotation) (units : Array Int)
    (free : Array Nat) : IO Denotation := do
  let mut out := base
  for x in units do
    let v := x.natAbs
    check (v > 0 && v ≤ d.n && !out.scope.testBit (v-1)) "literal scope"
    out := ⟨out.bits &&& d.mask x,out.scope ||| (1 <<< (v-1))⟩
  for v in free do
    check (d.shown.contains v && !out.scope.testBit (v-1)) "free scope"
    out := { out with scope := out.scope ||| (1 <<< (v-1)) }
  return out

def evaluateNode (d : Domain) (values : Array Denotation) (node : BDNNF.Node) :
    IO Denotation := do
  match node with
  | .conj kids units free =>
    let mut out : Denotation := ⟨d.all,0⟩
    for k in kids do
      check (k ≥ 2 && k < values.size) "bad AND child"
      let a := values[k]!
      check (a.scope &&& out.scope == 0) "overlapping children"
      out := ⟨out.bits &&& a.bits,out.scope ||| a.scope⟩
    attach d out units free
  | .choice arcs =>
    check (arcs.size == 2) "choice arity"
    let mut out : Denotation := ⟨0,0⟩
    for (ls,k) in arcs do
      check (k > 0 && k < values.size && ls.size == 1) "bad OR child"
      check (d.shown.contains ls[0]!.natAbs) "hidden decision"
      let a ← attach d values[k]! ls #[]
      check (out.bits &&& a.bits == 0 && (out.bits == 0 || a.scope == out.scope)) "ambiguous choice"
      out := ⟨out.bits ||| a.bits,a.scope⟩
    return out

def evaluate (d : Domain) (c : BDNNF.Circuit) : IO (Nat × Nat) := do
  let mut values : Array Denotation := #[⟨0,0⟩,⟨d.all,0⟩]
  let mut uses := Array.replicate (c.nodes.size+2) 0
  for node in c.nodes do
    let value ← evaluateNode d values node
    check (value.bits != 0) "dead formula"
    values := values.push value
    match node with
    | .conj kids .. => for k in kids do uses := uses.modify k (·+1)
    | .choice arcs => for (_,k) in arcs do uses := uses.modify k (·+1)
  check (c.root < values.size) "bad root"
  let mut shared := 0
  for k in [2:values.size] do
    check (k == c.root || uses[k]! > 0) "unreachable subgraph"
    if uses[k]! > 1 then shared := shared+1
  check (c.root == 0 || values[c.root]!.scope == 2^d.n-1) "root scope"
  return (values[c.root]!.bits,shared)

def oracle (i : Input) (d : Domain) (sat proj : Nat) : Answer := Id.run do
  let mut full := 0
  let mut visible := 0
  let mut den := 1
  let mut mass := Gauss.zero
  if let some w := i.weights then
    den := w.scaleDen
    for v in d.shown do den := den * w.den.getD v 1
  for m in [:2^i.vars] do
    if sat.testBit m then full := full+1
    if !proj.testBit m then continue
    visible := visible+1
    let mut term := Gauss.one
    if let some w := i.weights then
      term := w.scale
      for v in d.shown do
        let pair := w.num.getD v (.one,.one)
        term := term * (if m.testBit (v-1) then pair.1 else pair.2)
    mass := mass + term
  return ⟨full,visible,mass,den⟩

structure Expected where
  d : Domain
  sat : Nat
  proj : Nat
  count : Answer

def expected (i : Input) : IO Expected := do
  check (i.vars ≤ 12) "truth table too large"
  let d := domain i
  let sat := formula d i.cnf
  let proj ← project d sat false
  return ⟨d,sat,proj,oracle i d sat proj⟩

def compare (i : Input) (e : Expected) (ans : Answer) (c : BDNNF.Circuit) : IO Nat := do
  check (ans.models == e.count.models && ans.projections == e.count.projections) "count mismatch"
  check (ans.numerator == e.count.numerator && ans.denominator == e.count.denominator) "weight mismatch"
  check (c.count == ans.projections && c.vars == i.vars && c.projection == i.proj.map (fun _ => e.d.shown)) "circuit metadata"
  let (bits,k) ← evaluate e.d c
  check (bits &&& e.sat == bits) "invalid witness"
  check ((← project e.d bits true) == e.proj) "missing projected assignment"
  return k

def input (n : Nat) (rows : Search.Rows) (proj : Option (List Nat) := none)
    (weights : Option Weighting := none) : Input :=
  ⟨n,rows.map (fun row => row.map fun x => ⟨x.natAbs,decide (x > 0)⟩),proj,weights⟩

def eager : Schedule.Config :=
  { first := 1, cap := 1, reduceEvery := 1, reduceTarget := 0, lowLbd := 1 }

def run (i : Input) (ranks : Array Nat) (cache : Cache.State)
    (schedule : Schedule.Config) (indexed deferJump : Bool) :
    IO (Shared.Stats × Nat × Nat) := do
  let some rows := Search.normalize i | throw (IO.userError "bad input")
  let some (a,s,some c) := Shared.execute i rows 4000000 ranks cache schedule indexed
    (record := true) (deferJump := deferJump) | throw (IO.userError "recording declined")
  let shared ← compare i (← expected i) a c
  let some b := BDNNF.encode c | throw (IO.userError "encode declined")
  let some (_,g) := Direct.Read.read b | throw (IO.userError "decode declined")
  let _ ← compare i (← expected i) a g
  let some cond := Query.conditions i [] | throw (IO.userError "conditions declined")
  let vals := Query.evaluate g cond
  let z := cond.factor*vals[g.root]!
  check (z.n == a.projections && z.z == a.numerator) "weighted replay"
  for k in [:a.projections] do
    check ((Query.model g cond vals k).isSome) "unavailable witness"
  let solve := fun f => Shared.execute i rows f ranks cache schedule indexed true deferJump
  check ((solve s.used).isSome && (solve (s.used-1)).isNone) "fuel boundary"
  return (s,shared,c.nodes.size)

def directed : IO Unit := do
  let i := input 9 [[1,2],[-1,2],[1,3],[-1,4],[-2,5,6],[-2,7,8]]
  for indexed in [true,false] do
    let (stats,k,_) ← run i #[0,100000] {} eager indexed true
    check (stats.hits > 0 && k > 0) "no active sharing"
    for cap in [0,1,2] do
      let _ ← run i #[0,100000] { maxEntries := cap } eager indexed true
    let _ ← run i #[0,100000] { maxBytes := 1 } eager indexed true
    let _ ← run (input 3 [[1,2,3],[-1,-2,-3]]) #[0,100000] {} eager indexed true
    for keep in [true,false] do
      let _ ← run (input 3 [[-1,-2],[-2,3],[-2,-3]]) #[0,100000,1000] {} eager indexed keep
  let w : Weighting := ⟨#[(.one,.one),(.one,⟨-1,0⟩)],#[],.one,1⟩
  let _ ← run (input 2 [] none (some w)) #[] {} eager true true
  for j in [input 0 [],input 0 [[]],input 3 [] (some [])] do
    let _ ← run j #[] {} eager true true
  IO.println "Shared DAG, eviction, restart and cancellation tests passed."

private def next (state : Nat) := (1664525*state + 1013904223)%4294967296

def generate (seed : Nat) : Input := Id.run do
  let n := if seed%11 == 0 then 9 else 4+seed%6
  let mut state := next (seed+987654321)
  let mut rows : Search.Rows := []
  if seed%11 == 0 then
    rows := [[1,2],[-1,2],[1,3],[-1,4],[-2,5,6],[-2,7,8]]
  for j in [:if seed%11 == 0 then seed%4 else n+(state/1024)%(3*n)] do
    state := next state
    let mut row := []
    for k in [:2+(state/512)%3] do
      state := next state
      let v := if j < n && k < 2 then 1+(j+k)%n else 1+(state/32)%n
      row := (if state.testBit 22 then (v : Int) else -(v : Int)) :: row
    rows := row :: rows
  if seed%19 == 0 then rows := [1] :: rows
  if seed%79 == 0 then rows := [] :: rows
  let proj := match (seed/6)%5 with
    | 0 => none
    | 1 => some []
    | _ => some (((List.range n).map (·+1)).filter fun v => state.testBit (v+12))
  let mut pairs : Array (Gauss × Gauss) := #[]
  let mut den := #[]
  for v in [:n+1] do
    state := next state
    let a : Int := ((state/256)%5 : Nat)
    let b : Int := ((state/8192)%3 : Nat)
    let pos : Gauss := ⟨a-2,b-1⟩
    let neg : Gauss := if v%3 == 0 then ⟨2-a,1-b⟩ else ⟨b-1,3-a⟩
    pairs := pairs.push (pos,neg)
    den := den.push (1+state%5)
  let w : Weighting := ⟨pairs,den,⟨1,-2⟩,3⟩
  return input n rows proj (if seed%7 == 0 then none else some w)

def trial (i : Input) (seed modes : Nat) : IO Unit := do
  let e ← expected i
  let some rows := Search.normalize i | throw (IO.userError "bad generated input")
  for j in [:modes] do
    let mode := (j+seed)%4
    let cap := #[0,1,2,10000][mode]!
    let ranked := if seed%11 == 0 then #[0,100000] else #[]
    let schedule : Schedule.Config := match mode with
      | 1 => eager
      | 2 => { eager with policy := .luby, cap := 4, bumpReason := true, distill := 10000 }
      | _ => {}
    let indexed := (seed+mode)%2 == 0
    let keep := mode == 1 || mode == 3
    let inc := Search.incidence rows
    let key := if indexed then Indexed.key (Indexed.prepare rows) inc else Cache.pack rows
    let cache := Cache.insertKey { maxEntries := cap } key Search.zero 10000000
    let some (a,s,some c) := Shared.execute i rows 4000000 ranked cache schedule indexed
      (record := true) (deferJump := keep) | throw (IO.userError s!"declined mode {mode}")
    let _ ← compare i e a c
    let some (b,t,none) := Shared.execute i rows 4000000 ranked cache schedule indexed
      (record := false) (deferJump := keep) | throw (IO.userError "count-only declined")
    check (a.models == b.models && a.projections == b.projections &&
           a.numerator == b.numerator && a.denominator == b.denominator) "record affected count"
    check (s.decisions == t.decisions && s.hits == t.hits && s.evictions == t.evictions &&
           s.preserved == t.preserved && s.restarts == t.restarts && s.jumps == t.jumps)
      "record affected search"
    check (s.used ≥ t.used + c.nodes.size) "missing compiler fuel charge"

def exhaustive : IO Unit := do
  let mut choices : Array (List Int) := #[]
  for x in [1,2,3] do
    for y in [1,2,3] do
      if x ≥ y then continue
      for a in [(x:Int),-(x:Int)] do
        for b in [(y:Int),-(y:Int)] do choices := choices.push [a,b]
  for mask in [:4096] do
    let rows := ((List.range 12).filter mask.testBit).map fun k => choices[k]!
    for showBits in [:8] do
      let vs := ([1,2,3] : List Nat).filter fun v => showBits.testBit (v-1)
      trial (input 3 rows (some vs)) (mask*8+showBits) 1
    if mask%512 == 511 then IO.println s!"binary inputs={(mask+1)*8}"

end DiagramTests

def main (args : List String) : IO Unit := do
  DiagramTests.directed
  if args == ["--binary"] then return ← DiagramTests.exhaustive
  let n := (args.headD "30").toNat?.getD 30
  let first := (args[1]?.getD "1").toNat?.getD 1
  for j in [:n] do
    let seed := first+j
    try DiagramTests.trial (DiagramTests.generate seed) seed 4
    catch err => throw (IO.userError s!"seed {seed}: {err}")
  IO.println s!"Passed {n} random formulas in four cache modes."

