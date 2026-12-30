-- SPDX-License-Identifier: MIT
import Direct.Prefix
import Direct.Run

/- Bulk backbone detection and signed cofactor reuse, following Ganak's
control/backbone.hpp and control/cofactors.hpp. -/
namespace Direct.Cofactors
open Certify Search

structure Batch where
  pins : List Int := []
  queries : Nat := 0
  conflicts : Nat := 0
  initial : Nat := 0
  spent : Nat := 0
  unsat : Bool := false
deriving Inhabited, Repr

/-- The witness intersection only proposes literals. A joint counterexample
test must close at decision level zero before we install any proposals.
All temporary constraints and their learned descendants are discarded. -/
def discover (i : Input) (fuel : Nat) (limit := 160) : Option Batch := do
  guard (i.vars ≤ 32768 && i.cnf.length ≤ 100000)
  let setup := 1+i.vars+3*inputWork i
  guard (setup < fuel)
  let rs ← normalize i
  let mut left := fuel-setup
  let mut common : List Int := []
  let mut initial := 0
  let mut conflicts := 0
  for j in [:limit] do
    let scan := 1+i.vars+common.length
    guard (scan < left)
    let query := if j == 0 then rs else common.map Neg.neg :: rs
    let (t,unsat) ← Prefix.solve (← Trail.setup i.vars query (left-scan))
    conflicts := conflicts+t.conflicts
    left := t.db.left
    if unsat then return ⟨common,j+1,conflicts,initial,fuel-left,j == 0⟩
    if j == 0 then
      for x in t.db.values do
        if x != 0 then common := x :: common
      initial := common.length
    else
      let smaller := common.filter fun x => t.db.values[x.natAbs]! == x
      guard (smaller.length < common.length)
      common := smaller
    if common.isEmpty then return ⟨[],j+1,conflicts,initial,fuel-left,false⟩
  none

def install (i : Input) (b : Batch) : Input :=
  let extra := b.pins.map fun x => [(⟨x.natAbs,decide (x>0)⟩ : Lit)]
  { i with cnf := extra ++ i.cnf }

def report (b : Batch) :=
  s!"samples {b.queries} candidates {b.initial} forced {b.pins.length} conflicts {b.conflicts} unsat {b.unsat.toNat} sampleWork {b.spent}"

def conditioned (i : Input) (fuel : Nat) (indicators : List Nat := []) : Option (Answer × String) := do
  guard (i.weights.isNone)
  guard (i.vars ≤ 32768 && i.vars < fuel)
  let mask := i.shown
  for v in [1:i.vars+1] do guard (inProj mask v)
  let quota := min 12000000 (fuel/5)
  -- A failed sampling pass contributes no constraints. Prefix counting
  -- can proceed with the original input and its remaining allowance.
  let b := (discover i quota).getD { spent := quota }
  if b.unsat then return (⟨0,0,.zero,1⟩,report b)
  let (a,t) ← Prefix.count (install i b) (fuel-b.spent) { indicators, signedKeys := true }
  return (a,report b ++ s!" prefixes {t.prefixes} hits {t.hits} implied {t.implied} blocked {t.blocked} queries {t.queries} used {b.spent+t.used}")

def count (i : Input) (fuel : Nat) : Option (Answer × String) :=
  conditioned i fuel

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst

end Direct.Cofactors

namespace Direct.Common
open Certify Cofactors

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let b ← discover i (min 25000000 (fuel/3))
  if b.unsat then return (⟨0,0,.zero,1⟩,report b)
  let (a,st) ← Shared.run (install i b) (fuel-b.spent)
  return (a,report b ++ s!" used {b.spent+st.used}")

def run (i : Input) (fuel : Nat) := (count i fuel).map Prod.fst

end Direct.Common
