-- SPDX-License-Identifier: MIT
import Direct.Portfolio
import Direct.ComponentSearch
import Direct.Polynomial
import Direct.Affine
import Direct.Settings
import Direct.Export
import Direct.QueryIO
import Direct.Guided
import Direct.Cubes
import Direct.Blocked

open Direct Certify
open Direct.Query (fraction)

def summaryLine (a : Answer) :=
  s!"models {a.models} projections {a.projections} real {fraction a.numerator.re a.denominator} imag {fraction a.numerator.im a.denominator}"

def incrementalCLI (args : List String) : IO UInt32 := do
  let file :: rest := args | return 2
  if rest.length > 1 then return 2
  let some fuel := (rest.headD "20000000000").toNat? | return 2
  let .ok i := parseInput (← IO.FS.readFile file) | IO.eprintln "invalid DIMACS"; return 2
  let options : Shared.Options := { schedule := { policy := .luby, first := 32, reduceEvery := 64 } }
  let some initial := Incremental.start i fuel options | IO.println "declined"; return 1
  let mut state := initial
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    stdout.flush
    let line ← stdin.getLine
    if line.isEmpty then break
    let cmd :: rest := words line | stdout.putStrLn "invalid query"; continue
    if cmd == "reset" && rest.isEmpty then
      state := initial
      stdout.putStrLn "ok"
      continue
    if cmd == "stats" && rest.isEmpty then
      stdout.putStrLn (Incremental.describe state)
      continue
    if cmd == "union" || cmd == "outside" then
      let some cubes := Cubes.parse state rest | stdout.putStrLn "invalid query"; continue
      let some (a,next) := Cubes.count state cubes fuel (cmd == "outside") |
        stdout.putStrLn "declined"
        continue
      state := next
      stdout.putStrLn (summaryLine a)
      continue
    let some ls := rest.mapM String.toInt? | stdout.putStrLn "invalid query"; continue
    if !Incremental.valid state ls then
      stdout.putStrLn "invalid query"
      continue
    if cmd == "core" then
      let some (result,next) := Incremental.core state ls fuel | stdout.putStrLn "declined"; continue
      state := next
      match result with
      | none => stdout.putStrLn "sat"
      | some xs => stdout.putStrLn (String.intercalate " " (xs.map toString ++ ["0"]))
    else if cmd == "count" || cmd == "sat" then
      let some (a,next) := Incremental.ask state ls fuel | stdout.putStrLn "declined"; continue
      state := next
      if cmd == "count" then stdout.putStrLn (summaryLine a)
      else stdout.putStrLn (if a.models == 0 then "unsat" else "sat")
    else stdout.putStrLn "invalid query"
  return 0

def general (i : Input) (k : Nat) := (Shared.run i k).map Prod.fst

def extraModes := ["dispatch","dispatchtrace","addtrace","jointrace","domaintrace","symtrace","colors","colortrace","prefix","prefixtrace","prefixadd","prefixjoins","prefixshared",
  "harvest","harvesttrace","restartcubes","restarttrace","conflictcubes","componentcubes"]

def prefixInfo (t : Prefix.Stats) : String :=
  s!"dense {t.dense} diagrams {t.diagrams} searches {t.searches} prefixes {t.prefixes} blocked {t.blocked} hits {t.hits} attempts {t.attempts} queries {t.queries} implied {t.implied} overlaps {t.overlaps} used {t.used}"

def runExtraMode (i : Input) (fuel : Nat) (mode : String) : Option (Answer × String) := do
  if mode == "dispatch" || mode == "dispatchtrace" then return ← ComponentSearch.count i fuel
  if mode == "addtrace" then return ← Algebraic.count i fuel
  if mode == "jointrace" then return ← Join.count i fuel
  if mode == "domaintrace" then return ← DomainDP.count i fuel
  if mode == "symtrace" then
    let (a,t) ← Symmetry.runTrace i fuel
    return (a,s!"classes {t.classes} signs {t.signs} swaps {t.swaps} nodes {t.nodes} representatives {t.representatives} used {t.used}")
  if mode == "colors" || mode == "colortrace" then
    let (a,n) ← Finite.count i fuel true
    return (a,s!"skippedColors {n}")
  if mode.startsWith "prefix" then
    let backend : Prefix.Backend := match mode with
      | "prefixadd" => .diagram
      | "prefixjoins" => .joins
      | "prefixshared" => .shared
      | _ => .portfolio
    let (a,t) ← Prefix.count i fuel { backend }
    return (a,prefixInfo t)
  let trigger : Dynamic.Trigger := match mode with
    | "conflictcubes" => .conflicts
    | "componentcubes" => .components
    | _ => .decisions
  if mode.startsWith "harvest" then
    let (a,t) ← Dynamic.runWith i fuel { trigger, first := 2, ledger := some {} }
    return (a,Dynamic.describe t)
  let (a,t) ← Dynamic.runWith i fuel { trigger }
  return (a,Dynamic.describe t)

def solveFile (file : String) (fuel : Nat) (mode : String) : IO UInt32 := do
  let .ok i := parseInput (← IO.FS.readFile file) | IO.println "invalid DIMACS"; return 2
  if let some route := Extensions.routes.find? (fun r => r.trace == mode) then
    let some (a,info) := route.count i fuel | IO.println "declined"; return 1
    IO.println (summaryLine a)
    IO.println info
    return 0
  if extraModes.contains mode then
    let some (a,stats) := runExtraMode i fuel mode | IO.println "declined"; return 1
    IO.println (summaryLine a)
    if mode.endsWith "trace" then IO.println stats
    return 0
  if mode == "prepared" then
    let some (rs,_) := Shared.prepare i fuel {} | IO.println "declined"; return 1
    IO.println (toString rs)
    return 0
  if mode == "audit" then
    let some rs := Search.normalize i | return 2
    let some pre := Preprocess.run i.vars rs fuel | IO.println "declined"; return 1
    let some j := Jump.run i.vars rs fuel | IO.println "declined"; return 1
    IO.println s!"{j.sat} {j.conflicts} {j.jumps} {j.restarts} {j.decisions}|{pre.rows}|{j.learned}"
    return 0
  if mode == "auto" || mode == "autotrace" then
    let some (a,path) := Portfolio.auto i fuel | IO.println "declined"; return 1
    IO.println (summaryLine a)
    if mode == "autotrace" then IO.println s!"route {path}"
    return 0
  if mode == "bddtrace" || mode == "bddfront" then
    let some (a,w,n,peak) := DecisionDiagram.solve i fuel (mode == "bddfront") | IO.println "declined"; return 1
    IO.println (summaryLine a)
    if mode == "bddtrace" then IO.println s!"cut {w} nodes {n} peak {peak}"
    return 0
  if mode == "cubes" || mode == "cubetrace" then
    let some (a,t) := CubeSearch.run i fuel | IO.println "declined"; return 1
    IO.println (summaryLine a)
    if mode == "cubetrace" then
      IO.println s!"splits {t.splits} dead {t.dead} forced {t.forced} leaves {t.leaves} restarts {t.restarts} jumps {t.jumps}"
    return 0
  for (name,solve) in Portfolio.specialized do
    if name == mode then
      let some a := solve i fuel | IO.println "declined"; return 1
      IO.println (summaryLine a)
      return 0
  let opt := Shared.optionsFor mode
  if opt.isNone && !["compose","eliminate","hybrid","remainder","blocked","cut","compact","plain","pre","learn","guided"].contains mode then return 2
  let shared := opt.bind (Shared.run i fuel ·)
  let result := match mode with
    | "hybrid" => Settings.hybrid i fuel
    | "remainder" => Remainder.run i fuel Search.run general <|> general i fuel
    | "blocked" => (Blocked.run i fuel).map Prod.fst
    | "cut" => Cut.run i fuel general <|> general i fuel
    | "compact" => Compact.run i fuel general <|> general i fuel
    | "plain" => Search.run i fuel
    | "pre" => Guided.run i fuel true false
    | "learn" => Guided.run i fuel false true
    | "guided" => Guided.run i fuel
    | "compose" => Portfolio.compose i (fuel/2) <|> general i (fuel-fuel/2)
    | "eliminate" => Tables.extended i (fuel/3) <|> general i (fuel-fuel/3)
    | _ => shared.map Prod.fst
  let some a := result | IO.println "declined"; return 1
  IO.println (summaryLine a)
  if mode.endsWith "trace" then
    if let some (_,t) := shared then IO.println (Shared.describe t)
  return 0

def configurable (args : List String) : IO UInt32 := do
  let file :: opts := args | return 2
  let some config := Settings.read opts | IO.eprintln "invalid setting"; return 2
  let .ok i := parseInput (← IO.FS.readFile file) | IO.eprintln "invalid DIMACS"; return 2
  let some (a,info) := Settings.solve i config | IO.println "declined"; return 1
  IO.println (summaryLine a)
  if config.stats then IO.println info
  return 0

def partitionCLI (cmd : String) (args : List String) : IO UInt32 := do
  let file :: budget :: rest := args | return 2
  let some fuel := budget.toNat? | return 2
  let .ok i := parseInput (← IO.FS.readFile file) | return 2
  if cmd == "--components" then
    let opts : ComponentSearch.Options := {}
    let methods := if rest.isEmpty then opts.methods else rest
    if (ComponentSearch.select methods).isNone then
      IO.eprintln "unknown component method"
      return 2
    let some (a,t) := ComponentSearch.runWith i fuel { methods } | IO.println "declined"; return 1
    IO.println (summaryLine a)
    IO.println (ComponentSearch.describe t)
  else if cmd == "--cofactors" then
    let some indicators := rest.mapM String.toNat? | return 2
    let some (a,t) := Cofactors.conditioned i fuel indicators | IO.println "declined"; return 1
    IO.println (summaryLine a)
    IO.println t
  else if cmd == "--prefix" then
    let some indicators := rest.mapM String.toNat? | return 2
    let some (a,t) := Prefix.count i fuel { indicators } | IO.println "declined"; return 1
    IO.println (summaryLine a)
    IO.println (prefixInfo t)
  else
    let [kind,interval,limit] := rest | return 2
    let some first := interval.toNat? | return 2
    let some maxRestarts := limit.toNat? | return 2
    let trigger ← match kind with
      | "conflicts" => pure Dynamic.Trigger.conflicts
      | "decisions" => pure Dynamic.Trigger.decisions
      | "components" => pure Dynamic.Trigger.components
      | _ => return 2
    let ledger : Option CubeLedger.Config := if cmd == "--harvest" then some {} else none
    let some (a,t) := Dynamic.runWith i fuel { trigger, first, maxRestarts, ledger } |
      IO.println "declined"; return 1
    IO.println (summaryLine a)
    IO.println (Dynamic.describe t)
  return 0

def helpText := String.intercalate "\n" [
  "direct file.cnf [fuel [auto|autotrace|" ++ Extensions.modes ++ "|hamming|threshold|project|placement|relations|comparison|condition|sweep|circuit|finite|coverage|bdd|bddtrace|bddfront|symmetry|symtrace|colors|colortrace|prefix|prefixtrace|prefixadd|prefixjoins|prefixshared|dispatch|dispatchtrace|harvest|harvesttrace|restartcubes|restarttrace|conflictcubes|componentcubes|cubes|cubetrace|compose|affine|control|tables|joins|jointrace|domain|domaintrace|add|addtrace|residual|eliminate|hybrid|tuned|tunedtrace|distill|distilltrace|remainder|blocked|hyper|primal|adaptive|cut|reduce|reducetrace|defer|defertrace|score|live|compact|backbone|shared|trail|trace|tiny|packed|uncached|frontier|td|luby|dynamic|geometric|guided|prepared|plain|pre|learn|audit|search]]",
  "direct --prefix input.cnf fuel [indicator ...]",
  "direct --cofactors input.cnf fuel [indicator ...]",
  "direct --components input.cnf fuel [structural-mode ...]",
  "direct --harvest input.cnf fuel decisions|conflicts|components first maxRestarts",
  "direct --restart-cubes input.cnf fuel decisions|conflicts|components first maxRestarts",
  "direct --poly input.cnf dimensions [fuel] | --laurent input.cnf dimensions [fuel]",
  "direct --mod input.cnf modulus [fuel] (integer literal prices, modulus >= 2)",
  "direct --solve input.cnf [key=value ...] or direct --solve-batch",
  "  Toggles (0 or 1) include pre advanced compact backbone defer indexed binary bump update stats.",
  "  Integers include fuel entries bytes first cap restarts reduce target low tier2 distill.",
  "  rank=none|td|frontier|adaptive|hyper|primal  score=activity|combined|live",
  "  restart=linear|luby|geometric|dynamic",
  "direct --batch | --compile-batch | --compile-trail-batch",
  "direct --compile input.cnf output.bdnnf [fuel]",
  "direct --compile-trail input.cnf output.bdnnf [fuel]",
  "direct --query input.cnf [command ...]",
  "direct --query-trail input.cnf [command ...]",
  "direct --read diagram.bdnnf [command ...]",
  "direct --read-weighted diagram.bdnnf prices.cnf [command ...]",
  "direct --incremental input.cnf [fuel]"
]

def main (args : List String) : IO UInt32 := do
  let file :: opts := args | IO.eprintln helpText; return 2
  if file == "--help" || file == "-h" then
    IO.println helpText
    return 0
  if ["--poly","--laurent","--mod"].contains file then
    let path :: arg :: rest := opts | return 2
    if rest.length > 1 then return 2
    let some n := arg.toNat? | return 2
    let some fuel := (rest.headD "20000000000").toNat? | return 2
    let src ← IO.FS.readFile path
    if file == "--mod" then
      if n < 2 then return 2
      let .ok i := parseInput src | return 2
      if let some w := i.weights then
        if w.scale.im != 0 || w.scaleDen != 1 || w.den.any (· != 1) ||
            w.num.any (fun (a,b) => a.im != 0 || b.im != 0) then
          IO.eprintln "modular evaluation requires integer weights"
          return 2
      let some (a,_) := Portfolio.auto i fuel | IO.println "declined"; return 1
      IO.println s!"projections {a.projections} residue {a.numerator.re % (n:Int)}"
      return 0
    let some (k,z) := Polynomial.run src n (file == "--laurent") fuel |
      IO.eprintln "invalid polynomial input or work limit reached"
      return 1
    IO.println s!"projections {k} polynomial {z}"
    return 0
  if file == "--prefix" || file == "--cofactors" || file == "--components" || file == "--harvest" || file == "--restart-cubes" then return ← partitionCLI file opts
  if file == "--solve" then return ← configurable opts
  if file == "--read" then return ← Direct.Query.stored opts false
  if file == "--read-weighted" then return ← Direct.Query.stored opts true
  if file == "--incremental" then return ← incrementalCLI opts
  if file == "--query-trail" then return ← Direct.Query.cli opts true
  if file == "--query" then return ← Direct.Query.cli opts false
  if file == "--compile" || file == "--compile-trail" then
    let src :: dest :: rest := opts | return 2
    if rest.length > 1 then return 2
    let some fuel := (rest.headD "20000000000").toNat? | return 2
    return ← Export.write src dest fuel (file == "--compile-trail")
  if file == "--compile-trail-batch" then return ← Export.batch true
  if file == "--compile-batch" then return ← Export.batch false
  if file == "--batch" || file == "--solve-batch" then
    let stdin ← IO.getStdin
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      if file == "--solve-batch" then
        if (← configurable (words line)) == 2 then return 2
      else
        let [f,k,m] := words line | return 2
        let some fuel := k.toNat? | return 2
        if (← solveFile f fuel m) == 2 then return 2
    return 0
  let some fuel := (opts.headD "20000000000").toNat? | return 2
  if opts.length > 2 then return 2
  solveFile file fuel (opts[1]?.getD "auto")
