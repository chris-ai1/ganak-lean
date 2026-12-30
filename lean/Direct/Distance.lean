-- SPDX-License-Identifier: MIT
import Direct.DistanceCount

namespace Direct.Distance
open Lean Certify Search

inductive Method where
  | threshold
  | exposed
  | hamming
deriving BEq, Inhabited

def evaluate (i : Input) (rows : Rows) (vs : Array Nat) (syms : Symbols)
    (mode : Method) : M (Network × Profiles × String) := do
  let cfg := (⟨i.shown,i.weights⟩ : Config)
  let net ← split i rows vs syms (mode == .exposed)
  if mode == .hamming then
    let ball ← recognize net
    let (profiles,candidates,packed) ← ballProfiles cfg net ball
    return (net,profiles,s!"hamming center={ball.center} lo={ball.lo} hi={ball.hi} candidates={candidates} batches={(candidates+63)/64} packed={packed}")
  let (profiles,peak) ← thresholdProfiles cfg net
  return (net,profiles,s!"threshold outputs={net.outputs} peak={peak}")

/-- Threshold tests and Hamming sweeps use the same exact cone reduction.
An unsuccessful attempt forfeits its work allocation. Exposing a head
separately helps when a clause combines several threshold outputs into a
predicate which is not itself a threshold. -/
def solve (i : Input) (fuel : Nat) (forced : Option Method := none) :
    Option (Answer × String) := do
  guard (i.vars ≤ 65536 && i.vars < fuel && i.cnf.length ≤ 65536)
  guard ((i.proj.getD []).all (fun v => 0 < v && v ≤ i.vars))
  let raw := inputWork i
  let setup := 24*(1+i.vars+raw)
  guard (raw ≤ 1000000 && setup < fuel)
  let rows ← normalize i
  let shown := i.shown
  let vs := ((Array.range i.vars).map (·+1)).filter (inProj shown)
  guard (0 < vs.size && vs.size ≤ 256)
  let den := (i.weights.map (fun w => w.total i.vars (inProj shown))).getD 1
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  guard (den > 0)
  let (syms,arena) ← (symbols i rows vs).run (initial vs.size (fuel-setup))
  let modes : List Method := match forced with
    | some m => [m]
    | none =>
      if syms.aliases ≥ vs.size then [.hamming,.threshold,.exposed]
      else if syms.gates > 0 then [.threshold,.exposed,.hamming]
      else [.threshold,.hamming]
  let mut left := arena.left
  for mode in modes do
    let quota := if mode == modes.getLast?.getD .hamming then left else left/2
    left := left-quota
    let some ((net,profiles,trace),s) := (evaluate i rows vs syms mode).run {arena with left := quota}
      | continue
    let some (a,balance) := finish net profiles s.left | continue
    let ans : Answer := ⟨a.full,a.visible,scale*a.mass,den⟩
    return (ans,s!"distance {trace} shown={vs.size} aliases={syms.aliases} gates={syms.gates} hidden={net.hidden.length} tests={net.obligations.size} nodes={s.nodes.size} queries={profiles.size} work={fuel-left-balance}")
  none

def count (i : Input) (fuel : Nat) : Option (Answer × String) := solve i fuel

def run (i : Input) (fuel : Nat) : Option Answer := (count i fuel).map Prod.fst

end Direct.Distance
