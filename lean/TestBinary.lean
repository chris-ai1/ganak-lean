-- SPDX-License-Identifier: MIT
import Direct.Trail

/- Run lake build Direct.Trail, then lake env lean --run TestBinary.lean.
   Add 4096 for all binary databases on three variables. -/
namespace TestBinary
open Direct

def get {α : Type} (x : Option α) : IO α :=
  match x with
  | none => throw (IO.userError "unexpected decline")
  | some a => pure a

def check (b : Bool) (label : String) : IO Unit :=
  unless b do throw (IO.userError label)

def directed : IO Unit := do
  for unit in [false,true] do
    for restart in [false,true] do
      let extra : List Jump.Row := if unit then [[-3,1]] else []
      let rows := [[-3,2],[-2,1],[-3,4],[-3,-4,-1,-2]] ++ extra
      let first := if restart then 1 else 64
      let mut t ← get (Trail.setupWith 4 rows 10000 { first })
      for x in [1,2] do
        let (next,unsat) ← get (Trail.settle (Trail.decide t x))
        check (!unsat && next.conflicts == 0) "early conflict"
        t := next
      let decided := Trail.decide t 3
      let db ← get (Jump.propagate decided.db)
      let raw ← get (Learn.analyze db.trail (← get db.bad))
      check (raw.clause == [-3,-2,-1] && raw.jump == 2 && raw.lbd == 3) "preliminary cut"
      let (shorter,c) ← get (Jump.minimizeBinary db raw)
      let expected := if unit then [-3] else [-3,-1]
      check (c.clause == expected && c.jump+1 == c.lbd && c.lbd == expected.length)
        "deleted pivot reused or jump metadata stale"
      let work := db.left-shorter.left
      check ((Jump.minimizeBinary { db with left := work-1 } raw).isNone &&
             (Jump.minimizeBinary { db with left := work } raw).isSome) "work limit"
      let (done,unsat) ← get (Trail.settle decided)
      check (!unsat && done.restarts == restart.toNat && done.jumps == 1) "backjump"
      check (done.pool.size == 1 && done.pool[0]!.clause == expected &&
             done.db.binaryStats.tried == 1 &&
             done.db.binaryStats.removed == 3-expected.length) "retention"
      if !restart || unit then
        check (done.db.values[3]! == -3 && done.db.level == c.jump) "assertion"
  check ((Jump.BinaryStats.mk 200000 0).enabled &&
         !(Jump.BinaryStats.mk 200001 600003).enabled &&
         (Jump.BinaryStats.mk 200001 600004).enabled) "gain threshold"

/-- Evaluate all eight possible assignments in parallel. -/
def truth (row : Jump.Row) : Nat :=
  row.foldl (fun m x => m ||| #[0,0,170,85,204,51,240,15][Jump.slot x]!) 0

def binaries : Array Jump.Row := Id.run do
  let mut rs := #[]
  for x in [1,-1,2,-2,3,-3] do
    for y in [1,-1,2,-2,3,-3] do
      if x.natAbs < y.natAbs then rs := rs.push [x,y]
  return rs

def sweep (n : Nat) : IO Unit := do
  let mut cases := 0
  let mut trimmed := 0
  for mask in [:min 4096 n] do
    let mut rs := []
    for k in [:binaries.size] do
      if mask.testBit k then rs := binaries[k]! :: rs
    let worlds := rs.foldl (fun w c => w &&& truth c) 255
    let db ← get (Jump.setup 3 rs 1000)
    for signs in [:8] do
      let mut t := db
      let mut row := []
      for j in [:3] do
        let v : Int := j+1
        let x := if signs.testBit j then v else -v
        t := Jump.enqueue { t with level := j+1 } x none
        row := (-x) :: row
      let (r,c) ← get (Jump.minimizeBinary t ⟨row,2,3⟩)
      check (worlds &&& truth row == worlds &&& truth c.clause) s!"semantics {mask} {signs}"
      check (c.clause.head? == row.head? && c.jump == (c.clause[1]?.getD 0).natAbs
          && c.lbd == c.clause.length && r.binaryStats.removed == 3-c.lbd) "cut metadata"
      cases := cases+1
      trimmed := trimmed+r.binaryStats.removed
  IO.println s!"Binary minimization passed {cases} semantic checks, removed {trimmed} literals"

end TestBinary

def main (args : List String) : IO Unit := do
  TestBinary.directed
  TestBinary.sweep ((args.headD "128").toNat?.getD 128)
