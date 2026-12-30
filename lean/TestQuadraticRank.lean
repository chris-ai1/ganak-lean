-- SPDX-License-Identifier: MIT
import Direct.Quadratic
import Direct.Precheck

open Direct Certify Search Precheck Quadratic

def direct (n : Nat) (eqs : Array Poly) : Nat := Id.run do
  let mut count := 0
  for bits in [:2^n] do
    if eqs.all (fun p => !(p.foldl (fun b m => if bits &&& m == m then !b else b) false)) then
      count := count+1
  return count

def sample (seed : Nat) : Array Poly := Id.run do
  let mut s := seed
  let mut eqs := #[]
  for j in [:3] do
    let mut p := []
    for x in [0,2^(3+2*j),2^(4+2*j)] do
      for y in [0,1,2,4] do
        s := next s
        if s.testBit 17 then p := (x ||| y) :: p
    eqs := eqs.push (p.toArray.qsort (· < ·)).toList
  return eqs

def encoding (m k : Nat) (odd : Bool) : Input := Id.run do
  let mut rows : Rows := []
  let mut n := (m+1)*k
  for j in [:m] do
    let mut prev : Int := 0
    for t in [:k] do
      let x : Int := (j+1)*k+t+1
      let y : Int := t+1
      n := n+1
      let z : Int := n
      rows := [z,-x,-y] :: [-z,x] :: [-z,y] :: rows
      if t == 0 then prev := z
      else
        n := n+1
        let a : Int := n
        rows := [prev,z,-a] :: [-prev,-z,-a] :: [-prev,z,a] :: [prev,-z,a] :: rows
        prev := a
    rows := [if odd && j == 0 then prev else -prev] :: rows
  return {make n rows 0 with proj := none}

def main : IO Unit := do
  let fuel := 300000000
  for s in [:200] do
    let eqs := sample s
    let some (z,_,_) := Rank.count 9 eqs fuel | throw <| IO.userError s!"rank decline {s}"
    let want := direct 9 eqs
    unless z == want do throw <| IO.userError s!"rank {s} expected {want} got {z}"
  -- There are 2^32 settings of the common word. When it vanishes,
  -- all private words are free unless some equation requires odd parity.
  -- Otherwise each equation independently cuts its word in half.
  let m := 24
  let k := 32
  let mut eqs := #[]
  for j in [:m] do
    let mut row := []
    for t in [:k] do
      row := (2^t+2^(k+j*k+t)) :: row
    eqs := eqs.push row.reverse
  for odd in [false,true] do
    let rows := if odd then eqs.modify 0 (0 :: ·) else eqs
    let some (z,st) := average (k+m*k) rows {left := fuel} | throw <| IO.userError "large rank"
    let want := (2^k-1)*2^(m*(k-1)) + if odd then 0 else 2^(m*k)
    unless z == want && st.indicators ≥ 1 && st.sums == 0 do
      throw <| IO.userError s!"shared word {odd} got {z} expected {want}"
  for odd in [false,true] do
    let i := encoding 24 8 odd
    let some (a,t) := Quadratic.count i fuel | throw <| IO.userError "encoded rank"
    let want := (2^8-1)*2^(24*7) + if odd then 0 else 2^(24*8)
    unless a.models == want && a.projections == want do throw <| IO.userError s!"bad encoded rank {t}"
    IO.println t
  if (Rank.count 3 #[[3,5,6]] fuel).isSome then throw <| IO.userError "nonbipartite rank"
  if (Rank.count 9 (sample 1) 1).isSome then throw <| IO.userError "fuel"
  IO.println "rank 200 exact systems and 2 closed forms on 800 Boolean roots"
