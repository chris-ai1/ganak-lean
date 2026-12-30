-- SPDX-License-Identifier: MIT
import Direct.Structural

/- Structural dispatch at a cache miss inside the live search. Counting a
localized component is optional. Failed attempts never consume assignments
or alter the learned database. This path is independent of root composition. -/
namespace Direct.ComponentSearch
open Certify

structure Options where
  methods : List String := ["affine","tables","sweep","bdd","joins","domain","add"]
  minimum : Nat := 2
  maximum : Nat := 32768
  calls : Nat := 16
  perCall : Nat := 120000
  atRoot : Bool := false
  search : Shared.Options := { schedule := { policy := .luby, first := 32, reduceEvery := 64 } }

def select (names : List String) : Option (List (String × Portfolio.Solver)) :=
  names.mapM fun name => Portfolio.specialized.find? (fun m => m.1 == name)

/-- Keep signed literal numerators, discard global scale and denominator.
The caller already prices assigned and unconstrained variables outside
the cache key. The local input contains just the active variables. -/
def solve (methods : List (String × Portfolio.Solver)) (cfg : Search.Config)
    (part : Indexed.Part) (fuel : Nat) : Option (Search.Counts × String) := do
  let rows := part.problem.rows
  let setup := 1+4*part.vars.length+3*Search.volume rows
  guard (!methods.isEmpty && setup < fuel)
  let q := Cut.localize cfg ⟨rows,part.vars,0⟩ []
  let slice := (fuel-setup)/methods.length
  for (name,method) in methods do
    if let some z := Cut.count method q.input slice then
      guard (z.visible ≤ z.full && (z.full == 0) == (z.visible == 0))
      return (z,name)
  none

def runWith (i : Input) (fuel : Nat) (o : Options := {}) : Option (Answer × Shared.Stats) := do
  let methods ← select o.methods
  let (rows,left) ← Shared.prepare i fuel o.search
  let allowance := if o.search.ordering then min 2000000 (left/8) else 0
  let (ranks,scoring) := Shared.strategy i rows allowance o.search
  let cfg := o.search
  let cache : Cache.State := { maxEntries := cfg.entries, maxBytes := cfg.bytes }
  let policy : Shared.ComponentDispatch := {
    solve := solve methods
    minVars := o.minimum
    maxVars := o.maximum
    maxCalls := o.calls
    perCall := o.perCall
    allowance := (left-allowance)/2
    atRoot := o.atRoot }
  let (a,t,_) ← Shared.execute i rows (left-allowance) ranks cache cfg.schedule cfg.indexed
    false cfg.deferJump scoring (some policy)
  return (a,{ t with used := t.used+(fuel-left)+allowance })

def describe (s : Shared.Stats) : String :=
  let names := s.methods.map fun (name,n) => s!"via_{name} {n}"
  String.intercalate " " ([s!"attempts {s.dispatched} accepted {s.accepted} afterDecision {s.afterDecision} allocated {s.allocated}"] ++ names ++ [Shared.describe s])

def count (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let (a,t) ← runWith i fuel
  return (a,describe t)

def run (i : Input) (fuel : Nat) := (runWith i fuel).map Prod.fst

end Direct.ComponentSearch
