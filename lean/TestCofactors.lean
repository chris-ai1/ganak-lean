-- SPDX-License-Identifier: MIT
import Direct.Cofactors
import Direct.Precheck
open Certify Direct Direct.Precheck

private def plain (n : Nat) (rs : Search.Rows) : Input :=
  { make n rs 0 with proj := none, weights := none }

private def joint (n : Nat) (rs : Search.Rows) (s : Nat) : IO Nat := do
  let i := make n rs s
  let some b := Cofactors.discover i budget | throw <| IO.userError s!"backbone declined {s}"
  let mut common := ((List.range n).map (fun v => Int.ofNat (v+1))).flatMap fun x => [x,-x]
  let mut unsat := true
  for a in [:2^n] do
    if sat rs a then
      unsat := false
      common := common.filter fun x => a.testBit (x.natAbs-1) == decide (x>0)
  unless b.unsat == unsat && b.spent ≤ budget && (unsat ||
      (common.length == b.pins.length && common.all b.pins.contains)) do
    throw <| IO.userError s!"bad intersection {s} {repr rs} {repr b} {repr common}"
  check i (Common.run i budget) s!"joint {s}"
  let p := plain n rs
  check p (Cofactors.run p budget) s!"cofactors {s}"
  let relabeled := OrbitKey.relabel n rs (s%7)
  unless (oracle p).models == (oracle (plain n relabeled)).models do
    throw <| IO.userError s!"bad signed permutation {s}"
  return b.pins.length

def main (args : List String) : IO Unit := do
  let i := plain 8 [[1,2,3],[-1,-4,-5],[-1,6],[-1,7]]
  let some (a,s) := Prefix.count i budget { indicators := [1], signedKeys := true } |
    throw <| IO.userError "signed counter declined"
  check i (some a) "signed hit and distinct free factors"
  let some (_,u) := Prefix.count i budget { indicators := [1] } |
    throw <| IO.userError "baseline declined"
  unless s.hits == 1 && s.prefixes == 2 && u.hits == 0 do
    throw <| IO.userError s!"wrong reuse {repr s} {repr u}"
  unless OrbitKey.key 2 [[1,2]] != OrbitKey.key 3 [[1,2]] &&
      OrbitKey.key 3 [[1,2],[2,3]] 0 != OrbitKey.key 3 [[1,2,2,3]] 0 &&
      OrbitKey.key 2 [[1,2]] 0 != OrbitKey.key 2 [[-1,-2]] 0 do
    throw <| IO.userError "key collision under tied colors"
  let g := plain 3 [[1,2],[1,-2],[-1,3]]
  unless (Cofactors.discover g budget 1).isNone && (Cofactors.run g 1).isNone do
    throw <| IO.userError "uncertified proposal"
  let mut pins ← joint 3 [[1,2],[1,-2],[-1,3]] 7
  let count := arg args 0 256
  for j in [1:count+1] do
    let n := 3+j%7
    pins := pins+(← joint n (randomRows n (next j)) j)
  IO.println s!"{count} joint backbone, signed permutation and cofactor comparisons, {pins} forced literals including directed example"
