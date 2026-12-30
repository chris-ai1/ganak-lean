-- SPDX-License-Identifier: MIT
import Direct.DistanceBDD

namespace Direct.Distance
open Lean Certify Search

/-- Each obligation denotes predicate(shown) OR residual(hidden). Purely
hidden rows need no predicate. Hidden coordinates that disappear have
provably unique values, preserving the number of full assignments. -/
structure Network where
  visible : Array Nat
  hidden : List Nat
  base : Rows
  obligations : Array (Nat × List Int)
  aliases : Nat
  center : Nat
  gates : Nat
  outputs : Nat

def aliasMap (cfg : Config) (rows : Rows) : HashMap Nat Int := Id.run do
  let mut fixed : Trail := {}
  for c in rows do
    if let [x] := c then
      if !inProj cfg.shown x.natAbs then
        fixed := fixed.insert x.natAbs (decide (x > 0))
  let mut pairs : HashMap (Int × Int) Unit := {}
  let mut names : HashMap Nat Int := {}
  -- Units are used only to discover aliases. Their original clauses
  -- remain in the formula, even when two units contradict one another.
  for c in restrictRows rows fixed do
    let [a,b] := c | continue
    let (x,y) := if inProj cfg.shown a.natAbs then (a,b) else (b,a)
    if !inProj cfg.shown x.natAbs || inProj cfg.shown y.natAbs then continue
    if pairs.contains (-x,-y) then
      names := names.insert y.natAbs (if y < 0 then x else -x)
    pairs := pairs.insert (x,y) ()
  return names

structure Symbols where
  roots : Array Bool
  known : Array Bool
  ids : Array Nat
  used : Array Bool
  aliases : Nat
  center : Nat
  gates : Nat

/-- Feed the diagram only certified deterministic cones. Never orient
a definition into a shown bit. Cycles and one-sided implications stay
in the obligations, since they may admit multiple hidden witnesses. -/
def symbols (i : Input) (rows : Rows) (vs : Array Nat) : M Symbols := do
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let names := aliasMap cfg rows
  let mut roots := Array.replicate (i.vars+1) false
  let mut ids := Array.replicate (i.vars+1) 0
  let mut center := 0
  for j in [:vs.size] do
    let v := vs[j]!
    roots := roots.set! v true
    ids := ids.set! v (← make (j+1) 0 1)
  for (v,x) in names.toList do
    roots := roots.set! v true
    ids := ids.set! v (← literalNode ids[x.natAbs]! x)
    if x < 0 then center := center ||| 2^((← get).nodes[ids[x.natAbs]!]!.level-1)
  let cs := rows.toArray
  let defs := Circuit.detect i.vars cs
  let mut known := roots
  let mut used := Array.replicate cs.size false
  let mut gates := 0
  for _ in [:min 512 (i.vars+1)] do
    charge (i.vars+1)
    let before := gates
    for v in [1:i.vars+1] do
      if known[v]! then continue
      let some g := defs[v]! | continue
      charge g.deps.length
      if !g.deps.all (fun u => known[u]!) then continue
      ids := ids.set! v (← gateNode ids g)
      known := known.set! v true
      for j in g.ids do used := used.set! j true
      gates := gates+1
    if gates == before then break
  return ⟨roots,known,ids,used,names.size,center,gates⟩

/-- Group clauses by their exact remaining hidden clause H. The
conjunction of (H OR f_i) is H OR (AND_i f_i). This recovers signed
subset thresholds without assuming uniform clause order or signs. -/
def split (i : Input) (rows : Rows) (vs : Array Nat) (s : Symbols)
    (expose : Bool) : M Network := do
  let mut grouped : HashMap (List Int) Nat := {}
  let mut external := Array.replicate (i.vars+1) false
  let cs := rows.toArray
  for j in [:cs.size] do
    if s.used[j]! then continue
    let mut clause := #[]
    let mut pred := 0
    for x in cs[j]! do
      let v := x.natAbs
      if s.roots[v]! || (!expose && s.known[v]!) then
        pred ← combine true pred (← literalNode s.ids[v]! x)
      else
        if s.known[v]! then external := external.set! v true
        clause := clause.push x
    if pred == 1 then continue
    let key := (clause.qsort (· < ·)).toList
    let prev := grouped.getD key 1
    grouped := grouped.insert key (← combine false prev pred)
  let mut hidden := []
  let mut outputs := 0
  for v in [1:i.vars+1] do
    if !s.known[v]! || external[v]! then hidden := v :: hidden
    if external[v]! then
      -- Reintroduce just the heads read by tests. Their defining
      -- implications are complementary and jointly force one value.
      outputs := outputs+1
      let t := s.ids[v]!
      let pos := [(v : Int)]
      let neg := [-(v : Int)]
      grouped := grouped.insert neg (← combine false (grouped.getD neg 1) t)
      grouped := grouped.insert pos (← combine false (grouped.getD pos 1) (← invert t))
  let mut base := []
  let mut obligations := #[]
  for (row,pred) in grouped.toList do
    if pred == 0 then base := row :: base
    else if pred != 1 then obligations := obligations.push (pred,row)
  return ⟨vs,hidden,base,obligations,s.aliases,s.center,s.gates,outputs⟩

/-- Sufficient conflict diagrams from Horn and dual-Horn clauses. An
unproved implication is simply ignored. If a cycle has no initial
justification its least fixed point is false. -/
def horn (net : Network) (negative : Bool) : M Nat := do
  let mut rules := #[]
  let mut conflict := 0
  let rows := net.obligations ++ net.base.toArray.map (fun c => (0,c))
  for (pred,c) in rows do
    let heads := c.filter (fun x => decide (x < 0) == negative)
    if heads.length > 1 then continue
    let head := (heads.headD 0).natAbs
    let body := (c.filter (fun x => x.natAbs != head)).map Int.natAbs
    rules := rules.push (head,body,← invert pred)
  let mut forced : HashMap Nat Nat := {}
  for _ in [:min 512 (net.hidden.length+1)] do
    charge (rules.size+1)
    let mut changed := false
    for (head,body,condition) in rules do
      let mut root := condition
      for v in body do
        if root == 0 then break
        root ← combine false root (forced.getD v 0)
      if root == 0 then continue
      if head == 0 then
        conflict ← combine true conflict root
      else
        let old := forced.getD head 0
        let new ← combine true old root
        if new != old then
          forced := forced.insert head new
          changed := true
    if !changed then break
  return conflict

structure Ball where
  center : Nat
  lo : Nat
  hi : Nat
  conflict : Nat

def recognize (net : Network) : M Ball := do
  let n := net.visible.size
  let conflict ← combine true (← horn net false) (← horn net true)
  guard (conflict > 0)
  if conflict == 1 then return ⟨0,1,0,1⟩
  let inferred ← orientation conflict
  let centers := [net.center,inferred,0]
  let mut best : Ball := ⟨0,0,n,conflict⟩
  for c in centers do
    let lo ← distance conflict c 0
    let hi := n-(← distance conflict (c ^^^ (2^n-1)) 0)
    if hi-lo < best.hi-best.lo then best := ⟨c,lo,hi,conflict⟩
  guard (best.lo > 0 || best.hi < n)
  return best

end Direct.Distance
