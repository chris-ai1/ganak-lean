-- SPDX-License-Identifier: MIT
import Direct.Run
import Direct.Remainder
import Direct.Compact

namespace Direct.Settings
open Certify

structure Config where
  search : Shared.Options := {}
  fuel : Nat := 20000000000
  stats : Bool := false
  compact : Bool := false

def flag : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

def policy : String → Option Schedule.Policy
  | "linear" => some .linear
  | "luby" => some .luby
  | "geometric" => some .geometric
  | "dynamic" => some .dynamic
  | _ => none

def read (args : List String) : Option Config := do
  let mut c : Config := {}
  for arg in args do
    let [key,v] := arg.splitOn "=" | none
    let o := c.search
    let k := o.schedule
    match key with
    | "stats" => c := { c with stats := ← flag v }
    | "fuel" => c := { c with fuel := ← v.toNat? }
    | "compact" => c := { c with compact := ← flag v }
    | "pre" => c := { c with search := { o with preprocess := ← flag v } }
    | "advanced" => c := { c with search := { o with advanced := ← flag v } }
    | "backbone" => c := { c with search := { o with backbone := ← flag v } }
    | "defer" => c := { c with search := { o with deferJump := ← flag v } }
    | "indexed" => c := { c with search := { o with indexed := ← flag v } }
    | "entries" => c := { c with search := { o with entries := ← v.toNat? } }
    | "bytes" => c := { c with search := { o with bytes := ← v.toNat? } }
    | "rank" =>
      guard (["none","td","frontier","adaptive","hyper","primal"].contains v)
      c := { c with search := { o with
        ordering := v != "none"
        frontier := v == "frontier"
        adaptive := v == "adaptive"
        hyper := v == "hyper" || v == "primal"
        primal := v == "primal" } }
    | "score" =>
      let cfg ← match v with
        | "activity" => some none
        | "live" => some (some Score.live)
        | "combined" => some (some ({} : Score.Config))
        | _ => none
      c := { c with search := { o with scoring := cfg } }
    | _ =>
      let next ← match key with
        | "restart" => do pure { k with policy := ← policy v }
        | "restarts" => do pure { k with maxRestarts := ← v.toNat? }
        | "first" => do pure { k with first := ← v.toNat? }
        | "cap" => do pure { k with cap := ← v.toNat? }
        | "reduce" => do pure { k with reduceEvery := ← v.toNat? }
        | "target" => do pure { k with reduceTarget := ← v.toNat? }
        | "low" => do pure { k with lowLbd := ← v.toNat? }
        | "tier2" => do pure { k with tier2Lbd := ← v.toNat? }
        | "distill" => do pure { k with distill := ← v.toNat? }
        | "binary" => do pure { k with binaryMinimize := ← flag v }
        | "bump" => do pure { k with bumpReason := ← flag v }
        | "update" => do pure { k with updateLbdCutoff := ← flag v }
        | _ => none
      c := { c with search := { o with schedule := next } }
  guard (c.search.schedule.cap > 0 && c.search.schedule.first > 0)
  return c

/-- Recover all three observables after dense variable contraction.
The trace gives both original preprocessing counts and residual search. -/
def solve (i : Input) (c : Config) : Option (Answer × String) := do
  if !c.compact then
    let (a,t) ← Shared.run i c.fuel c.search
    return (a,Shared.describe t)
  let p ← Compact.prepare i c.fuel
  let (a,t) ← Shared.run p.input p.left c.search
  let t := { t with used := t.used+(c.fuel-p.left) }
  let info := s!"residual {p.input.vars} aliases {p.aliases} fixed {p.fixed} definitions {p.definitions}"
  let out : Answer := ⟨a.models*p.fullFactor,a.projections*p.visibleFactor,
    a.numerator*p.multiplier,a.denominator*p.denominator⟩
  return (out,info ++ " " ++ Shared.describe t)

def configured (i : Input) (fuel : Nat) : Option Answer :=
  (Shared.run i fuel { schedule := {
    policy := .luby, first := 64, reduceEvery := 256, reduceTarget := 256,
    bumpReason := true, updateLbdCutoff := true, distill := 25000 } }).map Prod.fst

/-- Spend a bounded part of the allowance on independent components.
A declined split leaves a separate budget for the original instance. -/
def hybrid (i : Input) (fuel : Nat) : Option Answer := do
  let cap := min 250000000 (fuel/4)
  if let some a := Remainder.run i cap configured configured then return a
  let remaining := fuel-cap
  let compactBudget := remaining/3
  if let some a := Compact.run i compactBudget configured then return a
  configured i (remaining-compactBudget)

end Direct.Settings
