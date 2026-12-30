-- SPDX-License-Identifier: MIT
import Direct.WordRecovery
import Direct.WordExpand
import Direct.WordProgram

/- Ordered-word conditioning for full, unweighted CNFs. Every accepted
control point, data gate and auxiliary has exactly one extension given its
inputs. Rank permutations, operand choices, source bits and declared free
variables remain counted separately. -/
namespace Direct.Words
open Lean Certify Search

/-- Drop dangling definitions only if total and unique. Their independent
inputs that lose their last occurrence remain counted as free variables. -/
def peel (n : Nat) (rs : CNF) (protect : Array Bool) (fuel : Nat) :
    Option (CNF × Nat × Nat) := do
  let idx := indexRows n rs
  let mut removed := Array.replicate rs.size false
  let mut eliminated := Array.replicate (n+1) false
  let mut left := fuel
  let mut free := 0
  for _ in [:min 512 (n+1)] do
    guard (left > n+rs.size)
    left := left-n-rs.size
    let mut changed := false
    for v in [1:n+1] do
      if protect[v]! || eliminated[v]! || idx[v]!.isEmpty then continue
      let ids := idx[v]!.filter (fun j => !removed[j]!)
      if ids.isEmpty then
        free := free+1
        eliminated := eliminated.set! v true
      else if ids.length ≤ 64 && (Circuit.table rs ids v).isSome then
        changed := true
        for id in ids do removed := removed.set! id true
        eliminated := eliminated.set! v true
    if !changed then break
  let mut kept := #[]
  for id in [:rs.size] do
    if !removed[id]! then kept := kept.push rs[id]!
  for v in [1:n+1] do
    if !protect[v]! && !eliminated[v]! && !idx[v]!.isEmpty && idx[v]!.all (fun id => removed[id]!) then
      free := free+1
  return (kept,free,left)

/-- Resolve units at either end of a source alias before assigning
diagram levels. Opposite endpoint signs are handled explicitly. -/
def sourcePins (n : Nat) (rows : CNF) (aliases : List Link) :
    Option (List (Link × Option Bool)) := do
  let mut pin := Array.replicate (n+1) (none : Option Bool)
  for row in rows do
    if let [v] := row then
      let value := decide (v > 0)
      guard (pin[v.natAbs]!.isNone || pin[v.natAbs]! == some value)
      pin := pin.set! v.natAbs (some value)
  let mut out := []
  for l in aliases do
    let x := pin[l.a]!
    let y := pin[l.b]!.map (fun b => b != l.flip)
    guard (x.isNone || y.isNone || x == y)
    out := (l,x <|> y) :: out
  return out

def sources (n : Nat) (t : Topology) (w : Wires) :
    Option (Array Bool × Array Bool × Array Nat × Nat × Nat) := do
  let mut known := Array.replicate (n+2) false
  known := known.set! (n+1) true
  let mut init := Array.replicate (n+2) 0
  let mut protect := known
  for port in w.ports do
    for x in port do protect := protect.set! x.natAbs true
  let mut aliases := w.aliases
  if t.special.isNone then
    -- In a compact layout a free source can be read by the target.
    for i in t.drivers do
      if !(t.args i).isEmpty then continue
      for x in w.ports[i]! do
        if x.natAbs ≤ n then aliases := ⟨x.natAbs,0,false⟩ :: aliases
  let resolved ← sourcePins n w.rows aliases
  let levels := (resolved.filter (fun pair => pair.2.isNone)).length
  guard (levels ≤ 128)
  let mask : Nat := if levels ≤ 8 then 2^(2^levels)-1 else 0
  init := init.set! (n+1) (max 1 mask)
  let mut k := 0
  for (l,pin) in resolved do
    let column := match pin with
      | some b => if b then max mask 1 else 0
      | none => if mask == 0 then 2*k+2 else Circuit.column mask k
    if pin.isNone then k := k+1
    for v in [l.a,l.b] do
      if v == 0 then continue
      guard (!known[v]!)
      protect := protect.set! v true
      known := known.set! v true
      init := init.set! v (if v == l.b && l.flip then (max mask 1) ^^^ column else column)
  return (known,protect,init,mask,levels)

/-- Excluding independently chosen source coordinates, every component
must belong to a single driver or the final target. -/
def split (n : Nat) (t : Topology) (w : Wires) (rows : CNF) (known : Array Bool) :
    Option (Array CNF) := do
  let ids := t.result :: t.drivers
  let mut extended := rows
  let mut scopes := Array.replicate (t.result+1) []
  for i in ids do
    let scope := (w.ports[i]! ++ (t.args i).flatMap (fun j => w.ports[j]!)).filter (fun x => !known[x.natAbs]!)
    scopes := scopes.set! i scope
    if !scope.isEmpty then extended := extended.push scope
  let root := roots extended (indexRows n extended) known
  let mut who := Array.replicate (n+1) (none : Option Nat)
  for i in ids do
    if let x :: _ := scopes[i]! then
      let r := root[x.natAbs]!
      guard (who[r]!.isNone)
      who := who.set! r (some i)
  let mut clauses : Array CNF := Array.replicate (t.result+1) #[]
  for row in rows do
    let r := row.foldl (fun u x => max u root[x.natAbs]!) 0
    let some i := who[r]! | none
    clauses := clauses.modify i (·.push row)
  return clauses

def prepare (n free : Nat) (t : Topology) (w : Wires) (fuel : Nat) : Option (Machine × Stats) := do
  let (known,protect,init,mask,levels) ← sources n t w
  let dataRows := w.rows.filter (fun r => r.length != 1 || !known[(r.headD 0).natAbs]!)
  let (rows,extra,left) ← peel n dataRows protect fuel
  let clauses ← split n t w rows known
  let ids := t.result :: t.drivers
  let mut programs := Array.replicate (t.result+1) (default : Program)
  let mut budget := left
  let mut blocked := []
  for i in ids do
    let args := t.args i
    for (j,k) in args.zipIdx do
      for (a,d) in t.blocked do
        if a == j then blocked := (i,k,d) :: blocked
    let inputs := args.toArray.map (fun j => w.ports[j]!)
    let (p,b) ← plan clauses[i]! inputs w.ports[i]! known budget
    programs := programs.set! i p
    budget := b
  let p := programs[t.result]!
  guard (budget ≥ p.cost)
  budget := budget-p.cost
  let st : Stats ← if mask == 0 then do
    let arena ← Diagram.start levels budget
    pure {left := arena.left, diagram := some arena}
  else pure {left := budget}
  let (target,stats) ← (p.invoke init mask []).run st
  let allowed := t.edges.toList.filterMap (fun (_,i,j) => if j == t.result then some i else none)
  return (⟨t.drivers,allowed,programs,blocked,init,mask,target,free+extra⟩,stats)

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  guard (i.weights.isNone && i.proj.isNone && i.vars ≥ 12 && i.vars ≤ 60000 && i.cnf.length ≤ 200000)
  let cost := 32*(inputWork i+i.vars+1)
  guard (cost < fuel)
  let rows ← normalize i
  guard (rows.all fun r => !r.isEmpty && r.length ≤ 64)
  let (n,cut,allowance) ← decode i.vars (expand i.vars rows.toArray) (fuel-cost)
  let (d,left) ← tables n cut allowance
  let topologyCost := 2048*cut.bits.size^2
  guard (topologyCost < left)
  let t ← infer d
  let w ← wiring n cut t
  let (m,budget) ← prepare n cut.free t w (left-topologyCost)
  let (z,s) ← (visit m m.drivers [] none).run budget
  let total := z <<< m.free
  let gates := m.programs.foldl (fun n p => n+p.steps.size) 0
  let detail := s!"compact {if t.special.isNone then 1 else 0} restored {n-i.vars} drivers {t.drivers.length} width {w.width} gates {gates} propagated {(m.programs.filter fun p => p.fallback.isSome).size} states {s.states.size} words {s.words.size} hits {s.hits} nodes {((s.diagram.map fun a => a.nodes.size).getD 0)} used {fuel-s.left}"
  return (⟨total,total,⟨total,0⟩,1⟩,detail)

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst
end Direct.Words
