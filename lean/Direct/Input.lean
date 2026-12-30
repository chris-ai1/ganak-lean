import Certify.Parse
namespace Direct
open Certify
def parseExpanded (s : String) : Parse Input := do
  if s.utf8ByteSize < 8192 then return ← parseCnf s
  let mut out := #[]
  let mut shown : Option (Array Nat) := none
  let mut largest := 0
  for line in s.splitOn "\n" do
    if line.utf8ByteSize ≥ 8192 then
      if let "c" :: "p" :: "show" :: vs := words line then
        if shown.isSome then throw "two show records"
        let mut ids := #[]
        let mut stop := false
        for word in vs do
          if stop then throw "early terminator in show record"
          let v ← nat word
          if v == 0 then stop := true
          else
            largest := max largest v
            ids := ids.push v
        if !stop then throw "unterminated show record"
        shown := some ids
        out := out.push "c p show 0"
        continue
    out := out.push line
  let some ids := shown | return ← parseCnf s
  let i ← parseCnf (String.intercalate "\n" out.toList)
  if largest > i.vars then throw "variable outside input"
  return { i with proj := some ids.toList }
/-- On large line-oriented CNFs, collapse adjacent identical clauses
before materializing literals. Check the original header count first.
A split clause or multiple clauses per line falls back to parseExpanded.
Keep all metadata and validate each retained clause with the usual parser. -/
def compressRuns (s : String) : Option String := do
  let mut header : Option (Nat × String × Nat) := none
  let mut previous := ""
  let mut out := #[]
  let mut total := 0
  let mut dropped := 0
  for line in s.splitOn "\n" do
    if line == previous && !previous.isEmpty then
      total := total+1
      dropped := dropped+1
      continue
    let tokens := words line
    match tokens with
    | [] => pure ()
    | "p" :: "cnf" :: n :: [m] =>
      guard header.isNone
      header := some (out.size,n,← m.toNat?)
    | first :: _ =>
      if !first.startsWith "c" then
        guard header.isSome
        let "0" :: xs := tokens.reverse | none
        for x in xs do
          let k ← x.toInt?
          guard (k != 0)
        previous := line
        total := total+1
    out := out.push line
  let some (idx,n,m) := header | none
  guard (m == total && dropped > 0)
  out := out.set! idx s!"p cnf {n} {m-dropped}"
  return String.intercalate "\n" out.toList

def parseInput (s : String) : Parse Input :=
  if s.utf8ByteSize < 65536 then parseExpanded s
  else parseExpanded ((compressRuns s).getD s)

def inputWork (i : Input) : Nat :=
  i.cnf.foldl (fun cost c => cost+1+c.length) (i.proj.getD []).length
end Direct
