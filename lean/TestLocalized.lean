-- SPDX-License-Identifier: MIT
import Direct.ComponentSearch
import Direct.Precheck
open Direct Certify Precheck

/- Exercise every new structural method as a local callback. Embed its
variables at descending even indices. Poison all unrelated prices. Only
the outer calculation may apply the global scale and denominator. -/
def embedded (i : Input) (rs : Search.Rows) : Search.Config × Indexed.Part := Id.run do
  let host := fun v => 2*(i.vars+1-v)
  let vars := ((List.range i.vars).map (·+1)).map host
  let mut shown := Array.replicate (2*i.vars+2) true
  let mut prices := Array.replicate (2*i.vars+2) ((⟨37,9⟩,⟨-12,5⟩) : Gauss × Gauss)
  let original := i.shown
  for v in [1:i.vars+1] do
    shown := shown.set! (host v) (inProj original v)
    let pair := match i.weights with
      | some w => (w.weights v true,w.weights v false)
      | none => (Gauss.one,Gauss.one)
    prices := prices.set! (host v) pair
  let w : Weighting := { num := prices, den := Array.replicate prices.size 37, scale := ⟨29,-31⟩, scaleDen := 13 }
  let remapped := rs.map fun c => c.map fun (x : Int) =>
    let y := Int.ofNat (host x.natAbs)
    if x < 0 then -y else y
  return (⟨some shown,some w⟩,⟨vars,Indexed.prepare remapped⟩)

def localCheck (name file : String) (want : Answer) : IO Unit := do
  let .ok i := parseInput (← IO.FS.readFile ("../examples/" ++ file ++ ".cnf")) |
    throw <| IO.userError s!"bad example {name}"
  let some rows := Search.normalize i | throw <| IO.userError "normalize"
  let (cfg,p) := embedded i rows
  let some methods := ComponentSearch.select [name] | throw <| IO.userError s!"unregistered {name}"
  let some (a,method) := ComponentSearch.solve methods cfg p 400000000 |
    throw <| IO.userError s!"declined {name}"
  let mass := match i.weights with
    | none => a.mass
    | some w => w.scale*a.mass
  let den := (i.weights.map fun w => w.total i.vars (inProj i.shown)).getD 1
  let got : Answer := ⟨a.full,a.visible,mass,den⟩
  unless method == name && same got want do
    throw <| IO.userError s!"bad local result {name} {repr got} {repr want}"
  IO.println s!"{name} full {a.full} projected {a.visible}"

def main : IO Unit := do
  for (name,file,k) in [("words","ordered-word",12),("labels","latin4",576),
    ("transfer","latin4",576),("anchor","subset-labels",12),
    ("selectors","optional-selectors",2),("moments","optional-selectors",2),
    ("cofactors","signed-cofactors",120),("common","joint-units",2),
    ("quadratic","dot-product",2016),("hulls","../tests/cnf-files/grouped_selector_count",12)] do
    localCheck name file ⟨k,k,⟨k,0⟩,1⟩
  for name in ["requests","separator"] do localCheck name "hidden-choice" ⟨4,3,⟨3,0⟩,1⟩
  localCheck "determined" "function-and-witness" ⟨6,4,⟨4,0⟩,1⟩
  localCheck "distance" "priced-ball" ⟨18,11,⟨197,-451⟩,81⟩
  IO.println "14 component methods passed"
