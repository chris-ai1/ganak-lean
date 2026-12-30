-- SPDX-License-Identifier: MIT
/- Shared support for the standalone preprocessing differential tests. -/
import Direct.Advanced
import Direct.Backbone
import Direct.Compact
import Direct.Remainder

namespace Direct.Precheck
open Lean Certify Search

def sat (rows : Rows) (assignment : Nat) : Bool :=
  rows.all fun c => c.any fun x => assignment.testBit (x.natAbs-1) == decide (x>0)

def next (s : Nat) : Nat := (1664525*s+1013904223)%4294967296

def randomRows (n seed : Nat) : Rows := Id.run do
  let mut s := next seed
  let mut rows := #[]
  for _ in [:s%14] do
    s := next s
    let size := 1+(s/131)%min 4 n
    let mut row := #[]
    let mut seen : HashMap Nat Unit := {}
    for _ in [:size+4] do
      if row.size == size then break
      s := next s
      let v := 1+(s/17)%n
      if seen.contains v then continue
      seen := seen.insert v ()
      row := row.push (if s.testBit 20 then (v : Int) else -(v : Int))
    rows := rows.push row.toList
  return rows.toList

def make (n : Nat) (rows : Rows) (seed : Nat) : Input := Id.run do
  let cnf := rows.map fun c => c.map fun x => (⟨x.natAbs,decide (x>0)⟩ : Lit)
  let mut shown := #[]
  let mut num : Array (Gauss × Gauss) := #[(.one,.one)]
  let mut den : Array Nat := #[1]
  let mut s := next seed
  for v in [1:n+1] do
    if seed%8 == 1 || (seed%8 != 2 && s.testBit 21) then shown := shown.push v
    s := next s
    let a : Gauss := ⟨Int.ofNat ((s/17)%5)-2,Int.ofNat ((s/43)%5)-2⟩
    let b : Gauss := ⟨Int.ofNat ((s/67)%5)-2,Int.ofNat ((s/71)%5)-2⟩
    let neg : Gauss := ⟨-a.re,-a.im⟩
    let lo := if seed%8 == 3 then a else if seed%8 == 4 then neg else b
    num := num.push (a,lo)
    den := den.push (1+s%7)
  let proj := if seed%8 == 1 then none else
    some (if seed%8 == 5 then shown.toList ++ shown.toList else shown.toList)
  let weights := if seed%8 == 0 then none else
    some ({num,den,scale := ⟨-3,2⟩,scaleDen := 5} : Weighting)
  return {vars := n,cnf,proj,weights}

/-- Independent brute force. Project only after evaluating a full model,
deduplicate images and apply prices once per distinct visible assignment. -/
def oracle (i : Input) : Answer := Id.run do
  let mut full := 0
  let mut images : HashMap Nat Unit := {}
  let mut z := Gauss.zero
  let shown := i.shown
  let mut mask := 0
  for v in [1:i.vars+1] do
    if inProj shown v then mask := mask + 2^(v-1)
  for a in [:2^i.vars] do
    if !i.cnf.all (fun c => c.any fun x => a.testBit (x.var-1) == x.pos) then continue
    full := full+1
    let b := a &&& mask
    if images.contains b then continue
    images := images.insert b ()
    let mut term := Gauss.one
    if let some w := i.weights then
      term := w.scale
      for v in [1:i.vars+1] do
        if inProj shown v then term := term*w.weights v (a.testBit (v-1))
    z := z+term
  let den := (i.weights.map (fun w => w.total i.vars (inProj shown))).getD 1
  return ⟨full,images.size,z,den⟩

def same (a b : Answer) : Bool :=
  a.models == b.models && a.projections == b.projections &&
  a.denominator > 0 && b.denominator > 0 &&
  a.numerator.re*b.denominator == b.numerator.re*a.denominator &&
  a.numerator.im*b.denominator == b.numerator.im*a.denominator

def check (i : Input) (actual : Option Answer) (tag : String) : IO Unit := do
  let some a := actual | throw <| IO.userError s!"unexpected decline {tag}"
  let b := oracle i
  unless same a b do throw <| IO.userError s!"mismatch {tag} got {repr a} expected {repr b}"

def verify (n : Nat) (rows rs : Rows) (tag : String) : IO Unit := do
  unless rs.all (fun c => c.all fun x => 0 < x.natAbs && x.natAbs ≤ n) do
    throw <| IO.userError s!"bad coordinate {tag}"
  for a in [:2^n] do
    unless sat rows a == sat rs a do
      throw <| IO.userError s!"bad transformation {tag} assignment={a} {rows} -> {rs}"

def arg (args : List String) (index fallback : Nat) : Nat :=
  ((args.get? index).bind String.toNat?).getD fallback

def budget := 50000000

def gate (t a b : Int) : Rows := [[-t,a,b],[t,-a],[t,-b]]

end Direct.Precheck
