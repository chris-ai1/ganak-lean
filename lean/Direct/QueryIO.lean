-- SPDX-License-Identifier: MIT
import Direct.Batch
import Direct.Read
import Direct.Shared
import Direct.Input

namespace Direct.Query
open Certify

def fraction (x : Int) (d : Nat) : String :=
  let g := x.natAbs.gcd d
  let n := x / (g : Int)
  if d == g then toString n else s!"{n}/{d/g}"

def render (c : Conditions) (v : Value) :=
  s!"{v.n} {fraction v.z.re c.denominator} {fraction v.z.im c.denominator}"

def request (i : Input) (g : BDNNF.Circuit) (args : List String) : Option String := do
  let cmd :: rest := args | none
  if cmd == "sat" then return ← satMany i g rest
  let indexed := cmd == "model" || cmd == "full"
  let rank ← if indexed then (rest.headD "").toNat? else some 0
  let mut ls := #[]
  for token in (if indexed then rest.drop 1 else rest) do
    let x ← token.toInt?
    ls := ls.push x
  let c ← conditions i ls.toList
  let vals := evaluate g c
  let total := c.factor*vals[g.root]!
  if cmd == "count" then return render c total
  if indexed then
    if rank ≥ total.n then return "none"
    let row ← model g c vals rank
    let mut out := #[]
    for v in [1:i.vars+1] do
      if cmd == "full" || inProj c.shown v then out := out.push (toString row[v]!)
    return String.intercalate " " (out.push "0").toList
  guard (cmd == "lits" || cmd == "core")
  if cmd == "core" && total.n == 0 then return "unsat"
  let masses := marginal g c vals
  let mut out := #[]
  for v in [1:i.vars+1] do
    if !inProj c.shown v then continue
    for x in [(v : Int),-(v : Int)] do
      let z := masses[slot x]!
      if cmd == "lits" then out := out.push s!"{x} {render c z}"
      else if z.n == total.n then out := out.push (toString x)
  return if cmd == "lits" then String.intercalate " | " out.toList
    else String.intercalate " " (out.push "0").toList

def serve (i : Input) (g : BDNNF.Circuit) (qs : List String) : IO UInt32 := do
  if !qs.isEmpty then
    let some line := request i g qs | IO.eprintln "invalid query"; return 2
    IO.println line
    return 0
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    stdout.putStrLn ((request i g (words line)).getD "invalid query")
    stdout.flush
  return 0

/-- Compile once, then answer successive queries without solving again. -/
def cli (args : List String) (trail := false) : IO UInt32 := do
  let file :: qs := args | IO.eprintln "usage: direct --query input.cnf [command ...]"; return 2
  let .ok i := parseInput (← IO.FS.readFile file) | IO.eprintln "invalid DIMACS"; return 2
  let some g := (if trail then Shared.compileTrail else Compile.run) i 20000000000 | IO.println "declined"; return 1
  serve i g qs

def limitedRead (path : String) : IO (Option ByteArray) := do
  let h ← IO.FS.Handle.mk path .read
  let mut data := ByteArray.empty
  repeat
    let block ← h.read 65536
    if block.size == 0 then break
    if data.size+block.size > 67108864 then return none
    data := data ++ block
  return some data

/-- Stored circuits have no literal prices. An optional DIMACS file
supplies prices on the same variable universe and projection. -/
def stored (args : List String) (weighted : Bool) : IO UInt32 := do
  let path :: rest := args | return 2
  let some (i,g) := (← limitedRead path).bind Read.read |
    IO.eprintln "invalid or unsupported diagram"
    return 2
  if !weighted then return ← serve i g rest
  let src :: qs := rest | return 2
  let .ok j := parseInput (← IO.FS.readFile src) | IO.eprintln "invalid DIMACS"; return 2
  if i.vars != j.vars || i.shown != j.shown then
    IO.eprintln "variable universe or projection differs"
    return 2
  serve { i with weights := j.weights } g qs
end Direct.Query

