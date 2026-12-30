-- SPDX-License-Identifier: MIT
import Direct.Cache

/- Signed cofactor matching following direct_count/control/cofactors.hpp.
Only for unweighted, fully visible cores. Color refinement proposes a
permutation and phase per variable. Equality is checked on the complete
renamed formula including the number of coordinates. -/
namespace Direct.OrbitKey
open Search

def mix (x : UInt64) : UInt64 :=
  let a := (x ^^^ (x >>> 31)) * 0x9e3779b97f4a7c15
  let b := (a ^^^ (a >>> 33)) * 0x94d049bb133111eb
  b ^^^ (b >>> 29)

def slot (x : Int) := 2*x.natAbs+(decide (x < 0)).toNat

def refine (n : Nat) (rs : Rows) (colors : Array UInt64) : Array UInt64 := Id.run do
  let mut update := Array.replicate (2*n+2) (0 : UInt64)
  for c in rs do
    let token := mix (c.foldl (fun h x => h+colors[slot x]!) c.length.toUInt64)
    for x in c do update := update.modify (slot x) (· + token)
  let mut out := #[0,0]
  for v in [1:n+1] do
    let p := mix update[2*v]!
    let q := mix update[2*v+1]!
    out := (out.push (mix (p+3*q))).push (mix (q+3*p))
  return out

def relabel (n : Nat) (rs : Rows) (rounds := 6) : Rows := Id.run do
  let mut colors := Array.replicate (2*n+2) (0 : UInt64)
  for _ in [:rounds] do colors := refine n rs colors
  let mut order := #[]
  for v in [1:n+1] do
    let p := colors[2*v]!
    let q := colors[2*v+1]!
    order := order.push (min p q,max p q,v)
  order := order.qsort fun (a,b,i) (x,y,j) =>
    a < x || (a == x && (b < y || (b == y && i < j)))
  let mut ids := Array.replicate (n+1) (0 : Int)
  for j in [:n] do
    let (_,_,v) := order[j]!
    let id := Int.ofNat (j+1)
    ids := ids.set! v (if colors[2*v]! > colors[2*v+1]! then id else -id)
  return rs.map fun c => c.map fun (x : Int) => if x < 0 then -ids[x.natAbs]! else ids[x.natAbs]!

def charge (n : Nat) (rs : Rows) := 6*(n+2*volume rs)+n*(1+n.log2)+volume rs

def key (n : Nat) (rs : Rows) (rounds := 6) : Cache.Key :=
  let packed := Cache.pack (relabel n rs rounds)
  Cache.key (Cache.put packed.bytes n)

end Direct.OrbitKey
