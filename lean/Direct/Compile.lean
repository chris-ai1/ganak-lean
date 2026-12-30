-- SPDX-License-Identifier: MIT
import Direct.BDNNF
import Direct.Cache

namespace Direct.Compile
open Lean Certify
structure Ref where
  id : Nat
  count : Nat
deriving Inhabited
def no : Ref := ⟨0,0⟩
def yes : Ref := ⟨1,1⟩
structure State where
  fuel : Nat
  nodes : Array BDNNF.Node := #[]
  memo : HashMap Cache.Key Ref := {}
  bytes : Nat := 0

def emit (s : State) (node : BDNNF.Node) (count : Nat) : Option (Ref × State) := do
  guard (s.nodes.size < 2000000 && s.fuel > 0)
  return (⟨s.nodes.size+2,count⟩,{ s with nodes := s.nodes.push node, fuel := s.fuel-1 })

def conj (s : State) (children : Array Ref) (units : Array Int) (free : Array Nat) :
    Option (Ref × State) := do
  if children.any (fun c => c.id == 0) then return (no,s)
  let kids := children.filter (fun c => c.id != 1)
  if units.isEmpty && free.isEmpty then
    if kids.isEmpty then return (yes,s)
    if kids.size == 1 then return (kids[0]!,s)
  let k := kids.foldl (fun x c => x*c.count) (2^free.size)
  emit s (.conj (kids.map (·.id)) units (free.qsort (· < ·))) k

def branch (rs : Search.Rows) (x : Int) :=
  Search.restrictRows rs (({} : Search.Trail).insert x.natAbs (decide (x > 0)))

def decideNode (s : State) (x : Int) (a b : Ref) : Option (Ref × State) := do
  if a.id == 0 then return ← conj s #[b] #[-x] #[]
  if b.id == 0 then return ← conj s #[a] #[x] #[]
  emit s (.choice #[(#[x],a.id),(#[-x],b.id)]) (a.count+b.count)

/-- Compile exactly the supplied scope. Cache only the active variables. -/
def visit (cfg : Search.Config) (depth : Nat) (rows : Search.Rows) (scope : List Nat)
    (s : State) : Option (Ref × State) := do
  match depth with
  | 0 => none
  | d+1 =>
    let (result,e) ← Search.propagate rows scope { fuel := s.fuel }
    let mut st := { s with fuel := e.fuel }
    let some (rs,t) := result | return (no,st)
    let cost := Search.volume rs+scope.length
    guard (st.fuel ≥ cost)
    st := { st with fuel := st.fuel-cost }
    let inc := Search.incidence rs
    let mut units := #[]
    let mut free := #[]
    for v in scope do
      if let some b := t.get? v then
        units := units.push (if b then (v : Int) else -(v : Int))
      else if !inc.contains v then
        if inProj cfg.shown v then free := free.push v
        else units := units.push (-(v : Int))
    if rs.isEmpty then return ← conj st #[] units free
    let key := Cache.pack rs
    if let some a := st.memo.get? key then return ← conj st #[a] units free
    let parts := Search.components cfg (rs.foldl Array.push #[]) inc
    let mut active := yes
    if parts.size == 1 then
      let p := parts[0]!
      let x : Int := p.pivot
      let rest := p.vars.erase p.pivot
      let (a,t1) ← visit cfg d (branch rs x) rest st
      let mut other := no
      st := t1
      if a.id == 0 || inProj cfg.shown p.pivot then
        let (b,t2) ← visit cfg d (branch rs (-x)) rest st
        st := t2
        other := b
      let (r,t3) ← decideNode st x a other
      st := t3
      active := r
    else
      let mut kids := #[]
      for p in parts do
        let (r,t1) ← visit cfg d p.rows p.vars st
        st := t1
        kids := kids.push r
        if r.id == 0 then break
      let (r,t2) ← conj st kids #[] #[]
      st := t2
      active := r
    let bytes := st.bytes+128+key.bytes.size+(active.count.log2/8)
    if bytes ≤ 67108864 && st.memo.size < 100000 then
      st := { st with memo := st.memo.insert key active, bytes }
    conj st #[active] units free

def compact (ns : Array BDNNF.Node) (root : Nat) : Array BDNNF.Node × Nat := Id.run do
  let mut live := (Array.replicate (ns.size+2) false).set! root true
  for i in [:ns.size] do
    let id := ns.size+1-i
    if !live[id]! then continue
    match ns[id-2]! with
    | .conj kids .. => for k in kids do live := live.set! k true
    | .choice arcs => for (_,k) in arcs do live := live.set! k true
  let mut ids := (Array.replicate (ns.size+2) 0).set! 1 1
  let mut out : Array BDNNF.Node := #[]
  for j in [:ns.size] do
    if !live[j+2]! then continue
    ids := ids.set! (j+2) (out.size+2)
    match ns[j]! with
    | .conj kids u f => out := out.push (.conj (kids.map (fun k => ids[k]!)) u f)
    | .choice arcs => out := out.push (.choice (arcs.map fun (ls,k) => (ls,ids[k]!)))
  return (out,ids[root]!)

def run (i : Input) (fuel : Nat) : Option BDNNF.Circuit := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let rows ← Search.normalize i
  let vs := (List.range i.vars).map (·+1)
  let shown := i.shown
  let cfg := (⟨shown,none⟩ : Search.Config)
  let (ref,s) ← visit cfg (min 1024 (2*i.vars+2)) rows vs { fuel }
  let (nodes,root) := compact s.nodes ref.id
  let proj := shown.map fun m => vs.filter (m.getD · false)
  return ⟨i.vars,proj,nodes,root,ref.count⟩
end Direct.Compile
