-- SPDX-License-Identifier: MIT
import Direct.Words
open Direct Direct.Words Certify

private def program : CNF :=
  #[[1,2,-3],[-1,-2,-3],[1,-2,3],[-1,2,3],[3,4],[-3,-4],[-5]]

private def concrete : IO Unit := do
  let build := fun rs => Words.compile rs #[[1],[2]] [3,4,5] (Array.replicate 6 false) 10000
  let some (p,_) := build program | throw <| IO.userError "gate compilation failed"
  unless p.steps.size == 3 do throw <| IO.userError "incorrect program length"
  for a in [0,1] do
    for b in [0,1] do
      let z := a ^^^ b
      unless p.eval (Array.replicate 6 0) 1 [[a],[b]] == some [z,1-z,0] do
        throw <| IO.userError "bad gate"
  for bad in [program.push [1,2],program.push [5],program.push [-4],program.extract 1 program.size] do
    unless (build bad).isNone do throw <| IO.userError "accepted malformed gate"
  unless (Words.compile program #[[1],[2]] [3,4,5] (Array.replicate 6 false) 1).isNone do
    throw <| IO.userError "compiled over budget"
  let m : Machine := ⟨[0],[0],#[p],[(0,0,9),(0,1,7)],Array.replicate 6 0,1,[0,1,0],0⟩
  let ranks := [1,1,2,2,2]
  let weights := choices m 0 ranks none
  unless weights == [([1,1],4),([1,2],6),([2,1],6),([2,2],9)] do
    throw <| IO.userError "rank multiplicities"
  unless choices m 0 ranks (some (9,2)) == [([1,1],4),([1,2],6),([2,1],4),([2,2],6)] do
    throw <| IO.userError "wrong penultimate exclusion"
  IO.println "word gates and rank multiplicities passed"

private def diagnose (i : Input) : IO Unit := do
  let some rs := Search.normalize i | throw <| IO.userError "normalize"
  let some (n,cut,_) := Words.decode i.vars (Words.expand i.vars rs.toArray) 200000000 | throw <| IO.userError "separate"
  IO.println s!"labels {cut.bits} guards {cut.switches.length}"
  let some (d,left) := tables n cut 200000000 | throw <| IO.userError "tables"
  IO.println s!"legal {d.legal}"
  let some t := infer d | throw <| IO.userError "rank codes"
  IO.println s!"drivers {t.drivers} special {t.special} blocked {t.blocked}"
  let some (ls,_) := unpack n cut t | throw <| IO.userError "parity"
  let some _ := roles n t ls | throw <| IO.userError "roles"
  let some w := wiring n cut t | throw <| IO.userError "alignment"
  IO.println s!"ports {w.ports}"
  let some (m,b) := prepare n cut.free t w left | throw <| IO.userError "program"
  let some (z,_) := (visit m m.drivers [] none).run b | throw <| IO.userError "order DP"
  IO.println s!"models {z <<< m.free}"

private def batch : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [path,f] := Certify.words line | throw <| IO.userError "expected path and fuel"
    let some fuel := f.toNat? | throw <| IO.userError "fuel"
    let .ok i := parseInput (← IO.FS.readFile path) | throw <| IO.userError "input"
    match Words.count i fuel with
    | none => stdout.putStrLn "declined"
    | some (a,t) =>
      unless a.models == a.projections && a.numerator.re == (a.models : Int) &&
          a.numerator.im == 0 && a.denominator == 1 do
        throw <| IO.userError "inconsistent answer"
      stdout.putStrLn s!"{a.models} {t}"
    stdout.flush

def main (args : List String) : IO Unit := do
  if args == ["batch"] then return ← batch
  concrete
  for path in args do
    let .ok i := parseInput (← IO.FS.readFile path) | throw <| IO.userError "input"
    diagnose i
