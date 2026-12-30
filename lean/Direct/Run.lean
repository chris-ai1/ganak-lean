-- SPDX-License-Identifier: MIT
import Direct.Shared
import Direct.Input
import Direct.Advanced
import Direct.Order
import Direct.Hyper
import Direct.Backbone

namespace Direct.Shared
open Certify

structure Options where
  preprocess : Bool := true
  deferJump : Bool := true
  scoring : Option Score.Config := none
  advanced : Bool := true
  ordering : Bool := true
  frontier : Bool := false
  hyper : Bool := false
  primal : Bool := false
  adaptive : Bool := false
  backbone : Bool := false
  schedule : Schedule.Config := {}
  indexed : Bool := true
  entries : Nat := 100000
  bytes : Nat := 67108864

def prepare (i : Input) (fuel : Nat) (o : Options) : Option (Search.Rows × Nat) := do
  guard (i.vars ≤ 2000000 && i.vars < fuel)
  let rawCost := inputWork i
  guard (rawCost < fuel)
  let mut rows ← Search.normalize i
  let mut left := fuel-rawCost
  if o.preprocess then
    let cap := min 5000000 (left/4)
    if let some p := Preprocess.run i.vars rows cap then
      rows := p.rows
      left := left-p.used
    else left := left-cap
  if o.advanced then
    let cap := min 3000000 (left/5)
    if let some p := Advanced.run i.vars rows cap then
      rows := p.rows
      left := left-p.used
    else left := left-cap
  if o.backbone then
    let cap := min 5000000 (left/4)
    if let some p := Backbone.run i.vars rows cap then
      rows := p.rows
      left := left-p.used
    else left := left-cap
  return (rows,left)

/-- Use a pair of bounded planning attempts in adaptive mode. Failure
only affects the decision order, leaving every clause in the search. -/
def strategy (i : Input) (rows : Search.Rows) (allowance : Nat) (o : Options) :
    Array Nat × Option Score.Config := Id.run do
  if allowance == 0 then return (#[],o.scoring)
  if o.frontier then return ((Order.frontier i.vars rows allowance).getD #[],o.scoring)
  if o.adaptive then
    if let some (rs,w) := Order.adaptive i.vars rows (allowance/2) then
      if w != 0 then return (rs,some { tdWeight := w })
  if o.hyper || o.adaptive then
    let cap := if o.adaptive then allowance/2 else allowance
    let cfg := Hyper.scoring i.vars rows cap i.shown (o.scoring.getD {}) { dual := !o.primal }
    return (#[],some (cfg.getD Score.live))
  return ((Order.plan i.vars rows allowance).getD #[],o.scoring)

def run (i : Input) (fuel : Nat) (o : Options := {}) : Option (Answer × Stats) := do
  let (rows,left) ← prepare i fuel o
  let allowance := if o.ordering then min 2000000 (left/8) else 0
  let (ranks,scoring) := strategy i rows allowance o
  let (a,t) ← count i rows (left-allowance) ranks { maxEntries := o.entries, maxBytes := o.bytes } o.schedule o.indexed o.deferJump scoring
  return (a,{ t with used := t.used + (fuel-left) + allowance })

def raw : Options := { deferJump := false, preprocess := false, advanced := false, ordering := false }

def optionsFor : String → Option Options
  | "trail" | "trace" => some raw
  | "defer" | "defertrace" => some { raw with deferJump := true }
  | "score" => some { raw with deferJump := true, scoring := some {} }
  | "live" => some { raw with deferJump := true, scoring := some Score.live }
  | "reduce" | "reducetrace" => some { raw with deferJump := true, schedule := { reduceEvery := 2, reduceTarget := 0, lowLbd := 1 } }
  | "hyper" => some { raw with ordering := true, hyper := true, deferJump := true }
  | "primal" => some { raw with ordering := true, hyper := true, primal := true, deferJump := true }
  | "adaptive" => some { adaptive := true }
  | "distill" | "distilltrace" => some { raw with
      deferJump := true
      schedule := { policy := .luby, first := 4, distill := 40000 } }
  | "tuned" | "tunedtrace" => some { raw with
      deferJump := true
      schedule := { policy := .luby, first := 8, reduceEvery := 16, reduceTarget := 32,
                    bumpReason := true, updateLbdCutoff := true, distill := 40000 } }
  | "tiny" => some { raw with entries := 3 }
  | "packed" => some { raw with indexed := false }
  | "uncached" => some { raw with entries := 0 }
  | "backbone" => some { raw with backbone := true }
  | "frontier" => some { raw with ordering := true, frontier := true }
  | "td" => some { raw with ordering := true }
  | "luby" => some { raw with schedule := { policy := .luby, first := 8 } }
  | "dynamic" => some { raw with schedule := { policy := .dynamic, first := 8 } }
  | "geometric" => some { raw with schedule := { policy := .geometric, first := 8 } }
  | "shared" | "search" => some {}
  | _ => none

def describe (s : Stats) : String :=
  s!"decisions {s.decisions} splits {s.splits} conflicts {s.conflicts} learned {s.learned} binaryTried {s.binaryTried} binaryRemoved {s.binaryRemoved} jumps {s.jumps} restarts {s.restarts} vivified {s.vivified} trimmed {s.trimmed} reductions {s.reductions} removed {s.removed} locked {s.locked} retries {s.retries} discarded {s.discarded} preserved {s.preserved} pruned {s.pruned} hits {s.hits} evictions {s.evictions} peak {s.peak} used {s.used}"
end Direct.Shared
