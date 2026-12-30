-- SPDX-License-Identifier: MIT
import Direct.Affine
import Direct.Input

/- Guarded comparisons from direct_count/control. Each atom is an
equation over GF(2), with its right hand side in bit zero. Split on a
frequent equation, propagate units, and count free coordinates by rank. -/
namespace Direct.Control
open Lean Certify Search Affine
abbrev Forms := List (List Nat)
def atom (x : Int) : Nat := 2^x.natAbs + if x > 0 then 1 else 0

def foldPairs (rows : Rows) (budget : Nat) : Option (Forms × Nat × Nat) := do
  let mut byScope : HashMap (List Nat) Rows := {}
  let mut left := budget
  for c in rows do
    guard (c.length ≤ 128 && c.length*c.length+1 ≤ left)
    left := left-(c.length*c.length+1)
    let key := ((c.foldl Array.push #[]).map Int.natAbs).qsort (· < ·)
    byScope := byScope.insert key.toList (c :: byScope.getD key.toList [])
  let mut out := []
  let mut pairs := 0
  for (_,cs) in byScope.toList do
    let mut pending : Rows := []
    for c in cs do
      let mut matched := false
      for d in pending do
        let price := 1+c.length*c.length
        guard (price ≤ left)
        left := left-price
        let [x,y] := c.filter (fun a => d.contains (-a)) | continue
        let common := c.filter (fun a => a != x && a != y)
        let cmp := 2^x.natAbs + 2^y.natAbs + if (x>0) == (y>0) then 1 else 0
        out := (cmp :: common.map atom) :: out
        pending := pending.erase d
        matched := true
        pairs := pairs+1
        break
      if !matched then pending := c :: pending
    for c in pending do out := c.map atom :: out
  return (out,pairs,left)

/-- Stop at the highest free variable. This suffices to tell a fixed
truth value from an equation on which both branches are feasible. -/
def reduce (b : Basis) (e : Nat) : Nat := Id.run do
  let mut x := e
  for _ in [:b.pivots.size+1] do
    if x < 2 then break
    let some r := b.pivots.get? x.log2 | break
    x := x ^^^ r
  return x

def simplify (base : Basis) (rs : Forms) : Basis × Forms × Nat := Id.run do
  let mut b := base
  let mut remaining := []
  let mut freq : HashMap Nat Nat := {}
  let mut best := 0
  let mut score := 0
  for c in rs do
    let mut keep := []
    let mut satisfied := false
    for e in c do
      let x := reduce b e
      if x == 0 then
        satisfied := true
        break
      if x > 1 then keep := x :: keep
    if satisfied then continue
    match keep with
    | [] => return ({b with inconsistent := true},[],0)
    | [e] => b := insert b e
    | _ =>
      remaining := keep :: remaining
      for e in keep do
        let k := e/2
        let s := 1+freq.getD k 0
        freq := freq.insert k s
        if s > score then
          best := 2*k
          score := s
  return (b,remaining,best)

def count (n : Nat) (base : Basis) (rs : Forms) (budget : Nat) : Option Nat := do
  let mut todo := [(base,rs)]
  let mut left := budget
  let mut total := 0
  for _ in [:budget+1] do
    let (b,cs) :: rest := todo | return total
    todo := rest
    let cost := (1+b.pivots.size)*(1+n/64)*(cs.foldl (fun w c => w+c.length+1) 1)
    guard (cost ≤ left)
    left := left-cost
    let (next,rows,pivot) := simplify b cs
    if next.inconsistent then continue
    if rows.isEmpty then
      total := total+2^(n-next.pivots.size)
    else if next.pivots.size > b.pivots.size then
      todo := (next,rows) :: todo
    else
      guard (pivot > 1)
      todo := (insert next pivot,rows) :: (insert next (pivot+1),rows) :: todo
  none

def run (i : Input) (fuel : Nat) : Option Answer := do
  guard (i.vars ≤ 4096 && i.weights.isNone)
  let work := (i.vars+1)*(1+i.vars/64)*(inputWork i+1)
  guard (work < fuel)
  let (eqs,rest) := extract (← normalize i)
  let shown := i.shown
  guard (rest.all fun c => c.all fun x => inProj shown x.natAbs)
  let (rs,pairs,left) ← foldPairs rest (fuel-work)
  guard (pairs > 0 || !eqs.isEmpty)
  let b := eqs.foldl insert {}
  if b.inconsistent then return ⟨0,0,.zero,1⟩
  let full ← count i.vars b rs left
  let mut hidden := 0
  let mut k := 0
  for v in [1:i.vars+1] do
    if !inProj shown v then
      hidden := hidden + 2^v
      k := k+1
  let restricted := eqs.foldl (fun t x => Affine.insert t (x &&& hidden)) {}
  let fiber := 2^(k-restricted.pivots.size)
  guard (full%fiber == 0)
  let projected := full/fiber
  return ⟨full,projected,⟨projected,0⟩,1⟩
end Direct.Control
