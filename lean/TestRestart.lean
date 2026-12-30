-- SPDX-License-Identifier: MIT
import Direct.Incremental

/- Run with lake env lean --run TestRestart.lean.
Exercise the eight-restart reserve and sixteenth-row boundary across
all deterministic schedules. Each independent block has 14 models. -/
namespace TestRestart
open Direct Certify Incremental

abbrev Cube := List Int
def budget := 5000000

def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

def get {α : Type} (x : Option α) (label : String) : IO α :=
  match x with
  | none => throw (IO.userError s!"unexpected decline {label}")
  | some a => pure a

def clause (xs : Cube) : Clause := xs.map fun x => ⟨x.natAbs,decide (x > 0)⟩

def input (n : Nat) (rs : List Cube) : Input :=
  { vars := n, cnf := rs.map clause }

def groupRows (j : Nat) : List Cube :=
  let v : Int := 4*j+1
  [[-v,-(v+1),-(v+2),v+3],[-v,-(v+1),-(v+2),-(v+3)]]

def exercise (policy : Schedule.Policy) (cap limit : Nat) : IO (Nat × Nat × Nat) := do
  let groups := 36
  let rs := (List.range groups).flatMap groupRows
  let i := input (4*groups) rs
  let cfg := { Shared.raw with
    schedule := { policy, first := 2, cap, maxRestarts := limit, reduceEvery := 1,
                  reduceTarget := 0, lowLbd := 1, tier2Lbd := 2 } }
  let mut s ← get (start i budget cfg) "fork input"
  let mut saved := 0
  let mut swept := 0
  for j in [:groups] do
    let x : Int := 4*j+1
    let (a,t) ← get (ask s [x,x+1,x+2] budget) "guard replay"
    check (a.models == 0 && t.trail.db.level == 0 && !t.trail.rootUnsat) "pin conflict"
    check (t.trail.learned == j+1 && t.replays == j+1) "conflict replay"
    check (t.trail.restarts == min limit ((j+1)/cap)) "restart limit"
    let skip := s.trail.restarts ≥ 8 && s.trail.pool.size < 16
    check (t.trail.reductions == s.trail.reductions+(if skip then 0 else 1)) "reserve"
    if skip then
      check (t.trail.pool.size == s.trail.pool.size+1) "recent row lost"
      saved := saved+1
    if !skip && s.trail.restarts ≥ 8 then
      check (t.trail.removed > s.trail.removed) "did not release reserve"
      swept := swept+1
    s := t
  check ((limit < 8 && saved == 0) || (limit ≥ 8 && saved > 0 && swept > 0))
    "reserve boundary not exercised"
  for pins in [[1,2,-3],[-1,2,3],[],[1,2,3]] do
    let (a,t) ← get (ask s pins budget) "model count"
    let expected := if pins == [1,2,3] then 0 else
      if pins.isEmpty then 14^groups else 2*14^(groups-1)
    check (a.models == expected && a.projections == expected && t.trail.restarts ≤ limit)
      "aggregation across retained rows"
    s := t
  return (saved,swept,s.trail.restarts)

def guards : IO Unit := do
  let mut skips := 0
  let mut cuts := 0
  let mut restarts := 0
  for k in [Schedule.Policy.linear,.luby,.geometric,.dynamic] do
    for cap in [1,2] do
      for limit in [0,7,8,10,128] do
        let (n,c,r) ← exercise k cap limit
        skips := skips+n
        cuts := cuts+c
        restarts := restarts+r
      IO.println s!"{repr k} cap {cap}, total skips {skips} cuts {cuts} restarts {restarts}"
      (← IO.getStdout).flush
end TestRestart

def main : IO Unit := TestRestart.guards

