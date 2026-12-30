import Direct.Run
import Direct.Input
namespace Direct.Export
open Certify

def roundtrip (c : BDNNF.Circuit) (data : ByteArray) : Bool :=
  match parseCircuit data with
  | .error _ => false
  | .ok (nodes,root,defs) => root == c.root && nodes.size == c.nodes.size && defs == 0

def write (file dest : String) (fuel : Nat) (trail := false) : IO UInt32 := do
  if ← System.FilePath.pathExists dest then
    IO.eprintln s!"destination exists {dest}"
    return 2
  let .ok i := parseInput (← IO.FS.readFile file) | IO.eprintln "invalid DIMACS"; return 2
  let some c := (if trail then Shared.compileTrail else Compile.run) i fuel | IO.println "declined"; return 1
  let some bytes := BDNNF.encode c | IO.println "declined"; return 1
  if !roundtrip c bytes then
    IO.eprintln "circuit failed to parse"
    return 2
  IO.FS.writeBinFile dest bytes
  IO.println s!"projections {c.count} nodes {c.nodes.size} bytes {bytes.size}"
  return 0

def batch (trail := false) : IO UInt32 := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [file,dest,k] := words line | return 2
    let some fuel := k.toNat? | return 2
    if (← write file dest fuel trail) == 2 then return 2
  return 0
end Direct.Export
