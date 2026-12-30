-- SPDX-License-Identifier: MIT
import Direct.Dynamic
import Direct.Precheck
open Direct Direct.CubeLedger Direct.Precheck Certify

def ensure (test : Bool) (msg : String) : IO Unit := do
  unless test do throw <| IO.userError msg

def plain (n : Nat) (rs : Search.Rows) : Input :=
  { make n rs 1 with weights := none, proj := none }

def trits (n code : Nat) : Cube := Id.run do
  let mut pins := []
  for v in [:n] do
    let d := code/3^v%3
    if d != 0 then pins := (if d == 1 then Int.ofNat (v+1) else -Int.ofNat (v+1)) :: pins
  return pins

def covers (pins : Cube) (m : Nat) : Bool :=
  pins.all fun x => m.testBit (x.natAbs-1) == decide (x>0)

def partitions : IO Unit := do
  for i in [:81] do
    let a := trits 4 i
    for j in [:81] do
      let b := trits 4 j
      let pieces := difference a b
      for m in [:16] do
        let actual := (pieces.filter (fun c => covers c m)).length
        ensure (actual == (covers a m && !covers b m).toNat) s!"difference {i} {j} {m}"

def stage (i : Input) (es : Cover) (cfg : CubeLedger.Config) (limit := 128) :
    IO (Archive × Cover × Search.Counts) := do
  let some rows := Search.normalize i | throw <| IO.userError "bad rows"
  let ctx : Search.Config := ⟨i.shown,i.weights⟩
  let some db := (Jump.setup i.vars rows budget).bind Jump.propagate | throw <| IO.userError "setup"
  let (initial,_) := CubeLedger.init ctx i.vars rows budget cfg
  let mut a := initial
  let mut total := Search.zero
  let mut pending : Cover := [[]]
  for pins in es do
    let cnf := i.cnf ++ pins.map (fun x => [⟨x.natAbs,decide (x > 0)⟩])
    let z := oracle { i with cnf, weights := i.weights.map (fun w => { w with scale := .one }) }
    let val : Search.Counts := ⟨z.models,z.projections,z.numerator⟩
    a := remember a cfg pins val
    total := Search.branches true total val
    pending := pending.flatMap fun c => difference c pins
  let env : Environment := ⟨db,cfg,ctx,rows,limit⟩
  let (arch,todo,z,_) := CubeLedger.restart env a pending total
  let mut sum := z
  for pins in todo do
    let cnf := i.cnf ++ pins.map (fun x => [⟨x.natAbs,decide (x > 0)⟩])
    let val := oracle { i with cnf, weights := i.weights.map (fun w => { w with scale := .one }) }
    sum := Search.branches true sum ⟨val.models,val.projections,val.numerator⟩
  let scale := (i.weights.map (·.scale)).getD Gauss.one
  let o := oracle i
  ensure (o.models == sum.full && o.projections == sum.visible && o.numerator == scale*sum.mass)
    s!"bad partition {repr arch.stats} {es} {todo}"
  return (arch,todo,z)

def directed : IO Unit := do
  let basic : CubeLedger.Config := { symmetry := false, extend := false }
  let (m,_,_) ← stage (plain 3 []) [[1,2],[-1,2],[1,-2],[-1,-2]] basic
  ensure (m.stats.merged == 3 && m.entries.length == 1) "sibling resolution"
  let (f,_,_) ← stage (plain 3 [[-1,2,3],[-1,2,-3]]) [[1,2]] basic
  ensure (f.stats.forced == 1 && f.entries.head!.pins == [1]) "failed pin"
  let (g,t,_) ← stage (plain 3 [[1,2],[-1,-2]]) [[1]] { extend := false }
  ensure (g.stats.images > 0 && g.stats.merged == 1 && t.isEmpty) "signed generator"
  let (u,_,_) ← stage (plain 3 [[1,2]]) [[1]] { extend := false }
  ensure (u.stats.images == 0 && u.stats.overlaps > 0) "overlap"
  let (s,_,_) ← stage (plain 3 [[-1,-2]]) [[1]] { extend := false }
  ensure (s.stats.images > 0 && s.stats.separations > 0) "SAT-disjoint images"
  let (h,_,_) ← stage { plain 3 [[1,2]] with proj := some [1,3] } [[1]] { extend := false }
  ensure (h.stats.images == 0) "projection preservation"
  pure ()

def prices : IO Unit := do
  let w : Weighting := { num := #[(.one,.one),(⟨2,3⟩,⟨-1,1⟩),(⟨3,0⟩,⟨0,4⟩)],
                         den := #[1,3,7], scale := ⟨-3,1⟩, scaleDen := 2 }
  let weighted := { plain 3 [[1,2]] with weights := some w }
  let (e,_,_) ← stage weighted [[1,2]] { symmetry := false }
  ensure (e.stats.extended > 0) "complex sibling prices"
  let (x,_,_) ← stage weighted [[1]] { extend := false }
  ensure x.generators.isEmpty "price preservation"
  let (y,_,_) ← stage (plain 3 []) [[1,2]] { work := 0 }
  ensure (y.stats.aborted == 1) "transactional abort"
  let (z,_,_) ← stage (plain 3 []) [[1,2]] { maximum := 0 }
  ensure (!z.complete && z.stats.extended == 0) "archive cap"
  IO.println "Ledger directed cases and 104976 assignment/cover checks passed"

def fuzz (count start : Nat) : IO Unit := do
  let mut restarts := 0
  let mut images := 0
  let mut ext := 0
  let mut merges := 0
  let mut forced := 0
  let mut fragments := 0
  for seed in [start:start+count] do
    let n := 4+seed%6
    let mut rs := (randomRows n seed).filter (fun c => c.length ≥ 2)
    if seed%3 == 0 then rs := rs ++ rs.map (fun c => c.map (-·))
    if seed%5 == 0 then rs := rs ++ rs.map (fun c => c.map fun x =>
      image ⟨1,2,seed%2 == 0⟩ x)
    if seed%7 == 0 then rs := (List.range (n-1)).map fun j => [Int.ofNat (j+1),Int.ofNat (j+2)]
    let input := make n rs seed
    let i := if seed%4 == 0 then input else if seed%4 == 1 then { input with weights := none } else plain n rs
    let trigger := if seed%6 == 1 then Dynamic.Trigger.components else .decisions
    let ledger : CubeLedger.Config := { work := if seed%13 == 0 then 100 else 200000, probeDepth := seed%3, maximum := if seed%11 == 0 then 3 else 128 }
    let c : Dynamic.Config := { options := if seed%7 == 1 then {} else Shared.raw, first := seed/2%3, trigger, maxPending := 2+seed%13, ledger := some ledger }
    let some (a,s) := Dynamic.runWith i budget c | throw <| IO.userError s!"ledger decline {seed}"
    check i (some a) s!"ledger {seed}"
    ensure (s.completed+s.ledger.cut == s.splits+1+s.ledger.fragments && s.search.used ≤ budget)
      s!"accounting {seed}"
    restarts := restarts+s.restarts
    images := images+s.ledger.images
    ext := ext+s.ledger.extended
    merges := merges+s.ledger.merged
    forced := forced+s.ledger.forced
    fragments := fragments+s.ledger.fragments
  IO.println s!"{count} random cases from {start}, restarts {restarts}, images {images}, extensions {ext}, merged {merges}, forced {forced}, fragments {fragments}"

def main (args : List String) : IO Unit := do
  partitions
  directed
  prices
  fuzz (arg args 0 256) (arg args 1 1)
