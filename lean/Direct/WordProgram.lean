-- SPDX-License-Identifier: MIT
import Direct.WordLayout
import Direct.WordForces

namespace Direct.Words
open Lean Search
abbrev Word := List Nat

structure Program where
  steps : Array Circuit.Gate
  inputs : Array Row
  output : Row
  cost : Nat
  fallback : Option (Array Bool × CNF) := none
  deriving Inhabited

/-- Only consume clauses when all but one signal are known, and their
truth table forces that signal to exactly one value on every input. -/
def compile (rows : CNF) (inputs : Array Row) (output : Row)
    (initial : Array Bool) (fuel : Nat) : Option (Program × Nat) := do
  let mut known := initial
  for port in inputs do
    for x in port do
      guard (!known[x.natAbs]!)
      known := known.set! x.natAbs true
  let mut steps := #[]
  let mut todo := List.range rows.size
  let mut left := fuel
  let mut cost := 1
  let volume := volume rows.toList
  for _ in [:min 512 (rows.size+1)] do
    if todo.isEmpty then break
    guard (left ≥ volume)
    left := left-volume
    let mut groups : HashMap Nat IDs := {}
    let mut pending := []
    for id in todo do
      let row := rows[id]!
      let unknown := row.filter (fun x => !known[x.natAbs]!)
      guard (!unknown.isEmpty)
      if let [v] := unknown then
        groups := groups.insert v.natAbs (id :: groups.findD v.natAbs [])
      else pending := id :: pending
    let before := steps.size
    for (v,ids) in groups.toList do
      if let some g := Circuit.table rows ids v then
        steps := steps.push g
        known := known.set! v true
        cost := cost + Search.volume g.terms
      else pending := ids ++ pending
    guard (before < steps.size)
    todo := pending
  guard (todo.isEmpty && output.all (fun x => known[x.natAbs]!))
  return (⟨steps,inputs,output,cost,none⟩,left)

def Program.eval (p : Program) (init : Array Nat) (mask : Nat) (args : List Word) : Option Word := do
  guard (p.fallback.isNone && args.length == p.inputs.size)
  let mut values := init
  for (port,word) in p.inputs.toList.zip args do
    guard (port.length == word.length)
    for (x,z) in port.zip word do values := values.set! x.natAbs (if x < 0 then z ^^^ mask else z)
  for g in p.steps do
    let z := Circuit.evaluate g.terms values mask
    values := values.set! g.out.natAbs (if g.out < 0 then z ^^^ mask else z)
  return p.output.map (Circuit.signal values mask)

/-- Reserve a bounded attempt to prove a total truth-table program.
Rows left unresolved are checked at each reachable invocation instead. -/
def plan (rows : CNF) (inputs : Array Row) (output : Row) (known : Array Bool)
    (fuel : Nat) : Option (Program × Nat) := do
  let cap := min fuel ((volume rows.toList)*(min 512 (rows.size+1)))
  if let some (p,left) := compile rows inputs output known cap then
    return (p,fuel-cap+left)
  guard (cap < fuel && !rows.isEmpty)
  return (⟨#[],inputs,output,1,some (known,rows)⟩,fuel-cap)

structure Machine where
  drivers : IDs
  allowed : IDs
  programs : Array Program
  blocked : List (Nat × Nat × Nat)
  initial : Array Nat
  mask : Nat
  target : Word
  free : Nat
  deriving Inhabited

structure Stats where
  left : Nat
  states : HashMap (IDs × IDs) Nat := {}
  words : Array Word := #[]
  lookup : HashMap Word Nat := {}
  memo : HashMap (Nat × IDs) Nat := {}
  hits : Nat := 0
  diagram : Option Diagram.Arena := none
  deriving Inhabited

abbrev M := StateT Stats Option

def charge (amount : Nat) : M Unit := do
  guard ((← get).left ≥ amount)
  modify fun s => { s with left := s.left-amount }

def withDiagram (op : Diagram.M Nat) : M Nat := do
  let st ← get
  let some arena := st.diagram | failure
  let some (x,next) := op.run { arena with left := st.left } | failure
  set { st with left := next.left, diagram := some next }
  return x

def Program.invoke (p : Program) (init : Array Nat) (mask : Nat) (args : List Word) : M Word := do
  let st ← get
  let arena := st.diagram.getD {left := st.left}
  let op : Diagram.M Word ← match p.fallback with
    | some (known,rows) => pure (Forces.evaluate mask known rows p.inputs p.output init args)
    | none => do
      if mask != 0 then
        let some word := p.eval init mask args | failure
        pure (pure word)
      else pure (Diagram.evaluate p.steps p.inputs p.output init args)
  let some (word,next) := op.run { arena with left := st.left } | failure
  set { st with left := next.left, diagram := if mask == 0 then some next else none }
  return word

def execute (m : Machine) (i : Nat) (args : IDs) : M Nat := do
  if let some x := (← get).memo.find? (i,args) then return x
  let p := m.programs[i]!
  charge (m.initial.size+p.cost*(1+m.mask.log2/64))
  let s ← get
  let w ← p.invoke m.initial m.mask (args.map (fun x => s.words[x]!))
  let id := s.lookup.findD w s.words.size
  guard (s.memo.size < 2200000)
  if id == s.words.size then
    guard ((id+1)*(w.length+1)*(1+m.mask.log2/64) ≤ 4000000)
    modify fun st => { st with lookup := st.lookup.insert w id, words := st.words.push w }
  modify fun st => { st with memo := st.memo.insert (i,args) id }
  return id

def score (m : Machine) (word : Word) : Nat := Id.run do
  let mut good := m.mask
  for (a,b) in word.zip m.target do good := good &&& (m.mask ^^^ a ^^^ b)
  let mut masks := #[]
  let mut step := 1
  for _ in [:m.mask.log2.succ.log2] do
    masks := masks.push (m.mask / (2^step+1))
    step := step*2
  return Circuit.pop good masks

/-- Enumerate independent ranks, grouping by equal word value. A ban
removes only the last occurrence, even if several ranks agree. -/
def choices (m : Machine) (i : Nat) (seen : IDs) (prev : Option (Nat × Nat)) :
    List (IDs × Nat) := Id.run do
  let mut opts := [([],1)]
  for k in [:m.programs[i]!.inputs.size] do
    let mut ranks := seen
    if let some (drv,v) := prev then
      if m.blocked.contains (i,k,drv) then ranks := ranks.erase v
    let counts := ranks.eraseDups.map (fun v => (v,(ranks.filter (· == v)).length))
    opts := opts.bind (fun (args,w) => counts.map fun (v,n) => (args ++ [v],w*n))
  return opts

/-- Cache continuations by remaining operators and the multiset of
earlier values. Only the last step can inspect the previous driver. -/
partial def visit (m : Machine) (remaining seen : IDs) (prev : Option (Nat × Nat)) : M Nat := do
  let finalStep := remaining.length == 1
  if !finalStep then
    if let some z := (← get).states.find? (remaining,seen) then
      modify fun st => { st with hits := st.hits+1 }
      return z
  charge (1+seen.length)
  let mut total := 0
  for i in remaining do
    if finalStep && !m.allowed.contains i then continue
    let mut generated : HashMap Nat Nat := {}
    charge (1+(1+seen.length)^m.programs[i]!.inputs.size*(8+seen.length))
    for (args,w) in choices m i seen (if finalStep then prev else none) do
      let id ← execute m i args
      generated := generated.insert id (generated.findD id 0 + w)
    for (id,mult) in generated.toList do
      if finalStep then
        charge ((1+m.mask.log2/64)*(m.target.length+1))
        let word := (← get).words[id]!
        let n ← if m.mask == 0 then withDiagram (Diagram.score word m.target) else pure (score m word)
        total := total+mult*n
      else
        let more := ((id :: seen).toArray.qsort (· < ·)).toList
        let rest ← visit m (remaining.erase i) more (some (i,id))
        total := total+mult*rest
  if !finalStep then
    guard ((← get).states.size < 850000)
    modify fun st => { st with states := st.states.insert (remaining,seen) total }
  return total
end Direct.Words
