-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Partition on independent variables only. Previously counted leaves
remain outside subsequent cubes even when the shared solver restarts.
Forced pins are omitted because propagation already derives them. -/
namespace Direct.CubeSearch
open Certify Search Incremental

structure Node where
  rows : Rows
  pins : List Int
  depth : Nat

structure Stats where
  splits : Nat := 0
  dead : Nat := 0
  forced : Nat := 0
  leaves : Nat := 0
  restarts : Nat := 0
  jumps : Nat := 0

def pivot (cfg : Config) (rows : Rows) : Nat := Id.run do
  let mut best := 0
  let mut score := 0
  for (v,ids) in (incidence rows).toList do
    if !inProj cfg.shown v then continue
    let s := ids.length
    if s > score || (s == score && v < best) then
      score := s
      best := v
  return best

def run (i : Input) (fuel : Nat) (depth := 4) : Option (Answer × Stats) := do
  guard (depth ≤ 12)
  let mut s ← start i fuel { schedule := { policy := .luby, first := 16, reduceEvery := 64 } }
  let mut left := s.trail.db.left
  let mut total : Answer := ⟨0,0,.zero,s.denominator⟩
  let mut todo : List Node := [⟨s.problem.rows,[],depth⟩]
  let mut info : Stats := {}
  for _ in [:2^(depth+1)] do
    let node :: rest := todo |
      let stats := (s.book.close s.trail).stats
      return (total,{info with restarts := stats.restarts, jumps := stats.jumps})
    todo := rest
    if node.depth > 0 then
      let budget := min 250000 (left/16)
      if let some (out,rem) := Preprocess.closure node.rows [] budget then
        left := left-(budget-rem)
        let some (rs,t) := out |
          info := {info with dead := info.dead+1}
          continue
        let v := pivot s.ctx.cfg rs
        if v != 0 then
          let x : Int := v
          let a : Node := ⟨[x] :: rs,x :: node.pins,node.depth-1⟩
          let b : Node := ⟨[-x] :: rs,-x :: node.pins,node.depth-1⟩
          todo := a :: b :: todo
          info := {info with splits := info.splits+1, forced := info.forced+(if node.pins.isEmpty then t.size else t.size-1)}
          continue
      else left := left-budget
    let (a,next) ← ask s node.pins.reverse left
    guard (a.denominator == total.denominator && next.trail.db.left ≤ left)
    s := next
    left := s.trail.db.left
    total := ⟨total.models+a.models,total.projections+a.projections,
              total.numerator+a.numerator,total.denominator⟩
    info := {info with leaves := info.leaves+1}
  none
end Direct.CubeSearch
