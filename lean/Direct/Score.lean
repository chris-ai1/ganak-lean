-- SPDX-License-Identifier: MIT
import Direct.Indexed
import Direct.Trail

/- Decision scoring from Counter::score_parts_of. Integer units give
the ratio of the activity and residual-frequency divisors 10 and 25.
Tree and hypergraph hints affect ordering only. -/
namespace Direct.Score
open Certify

structure Config where
  actWeight : Nat := 5
  freqWeight : Nat := 2
  binaryBonus : Nat := 0
  ternaryBonus : Nat := 0
  tdWeight : Nat := 1
  hcWeight : Nat := 1
  hcscore : Array Nat := #[]
  decay : Nat := 100
deriving Inhabited, Repr

def live : Config := { actWeight := 0, freqWeight := 8, binaryBonus := 4, ternaryBonus := 1 }

structure Parts where
  act : Nat
  freq : Nat
  td : Nat
  hc : Nat
deriving Repr, Inhabited

def Parts.total (p : Parts) := p.act+p.freq+p.td+p.hc

def decayed (w restarts ratio : Nat) : Nat := Id.run do
  if ratio ≥ 100 then return w
  let mut v := w
  for _ in [:min restarts 4096] do
    if v == 0 then break
    v := v*ratio/100
  return v

def scoreParts (v : Nat) (t : Trail.State) (ranks : Array Nat) (degree bonus : Nat)
    (cfg : Config) : Parts :=
  ⟨cfg.actWeight*t.db.activity.getD v 0, cfg.freqWeight*degree+bonus,
   decayed (cfg.tdWeight*ranks.getD v 0) t.restarts cfg.decay,
   decayed (cfg.hcWeight*cfg.hcscore.getD v 0) t.restarts cfg.decay⟩

/-- Decide visible coordinates first. A hidden split may then use
existential summation and retain just one witness. -/
def pick (cfg : Search.Config) (p : Indexed.Part) (t : Trail.State)
    (ranks : Array Nat) (inc : Search.Incidence) (settings : Config) : Int := Id.run do
  let mut best := 0
  let mut top := 0
  let mut shown := false
  for v in p.vars do
    let visible := inProj cfg.shown v
    if shown && !visible then continue
    let ids := inc.findD v []
    let mut bonus := 0
    if settings.binaryBonus+settings.ternaryBonus != 0 then
      for id in ids do
        if let some row := p.problem.items[id]? then
          match row.lits with
          | [_,_] => bonus := bonus+settings.binaryBonus
          | [_,_,_] => bonus := bonus+settings.ternaryBonus
          | _ => pure ()
    let score := (scoreParts v t ranks ids.length bonus settings).total
    if best == 0 || (visible && !shown) || score > top then
      best := v
      top := score
      shown := visible
  return if t.db.phase[best]! then best else -(best:Int)

end Direct.Score

