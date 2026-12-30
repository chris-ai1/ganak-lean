-- SPDX-License-Identifier: MIT
import Direct.Input
import Direct.Shared

/- Exact rational polynomial and Laurent evaluation on the shared
decision diagram. Hidden witnesses contribute unit weight. -/
namespace Direct.Polynomial
open Lean Certify
abbrev Powers := Array Int
abbrev Poly := HashMap Powers Rat
abbrev Prices := HashMap Int Poly

def put (p : Poly) (k : Powers) (a : Rat) : Poly :=
  let v := a+p.getD k (mkRat 0 1)
  if v.num == 0 then p.erase k else p.insert k v

def unit (n : Nat) : Poly := ({} : Poly).insert (Array.replicate n 0) (mkRat 1 1)

def plus (p q : Poly) : Poly := q.fold put p

def times (p q : Poly) : Option Poly := do
  guard (p.size*q.size ≤ 500000)
  let mut out : Poly := {}
  let terms := q.toList
  for (x,a) in p.toList do
    for (y,b) in terms do
      let k := (Array.range x.size).map (fun j => x[j]!+y[j]!)
      out := put out k (a*b)
    guard (out.size ≤ 50000)
  return out

def factor (p : Powers) (s : String) (laurent : Bool) : Option Powers := do
  guard (s.startsWith (if laurent then "z" else "x"))
  let name :: rest := (s.drop 1).toString.splitOn "^" | none
  let j ← name.toNat?
  guard (j < p.size && rest.length ≤ 1)
  let raw := rest.headD "1"
  let t := if raw.startsWith "(" && raw.endsWith ")" then ((raw.drop 1).dropEnd 1).toString else raw
  let e ← t.toInt?
  guard (laurent || e ≥ 0)
  return p.modify j (·+e)

def parseTerm (n : Nat) (s : String) (laurent : Bool) : Option (Powers × Rat) := do
  let neg := s.startsWith "-"
  let body := if neg || s.startsWith "+" then (s.drop 1).toString else s
  let mut a := mkRat (if neg then -1 else 1) 1
  let mut p := Array.replicate n (0:Int)
  for token in body.splitOn "*" do
    if token.startsWith "z" || token.startsWith "x" then
      p ← factor p token laurent
    else
      let .ok (u,d,[]) := fraction token.toList | none
      a := a * mkRat u d
  return (p,a)

def parseWeight (n : Nat) (s : String) (laurent : Bool) : Option Poly := do
  guard (!s.isEmpty && s.utf8ByteSize ≤ 65536)
  let mut out : Poly := {}
  let mut t := ""
  let mut prev := ' '
  for c in s.toList do
    if (c == '+' || c == '-') && !t.isEmpty && !['^','(','e','E'].contains prev then
      let (k,a) ← parseTerm n t laurent
      out := put out k a
      t := ""
    t := t.push c
    prev := c
  let (k,a) ← parseTerm n t laurent
  return put out k a

def read (src : String) (n : Nat) (laurent : Bool) : Option (Input × Prices × Poly) := do
  guard (0 < n && n ≤ 32)
  let mut lines := #[]
  let mut prices : Prices := {}
  let mut scale := unit n
  let mut maxId := 0
  for line in src.splitOn "\n" do
    let tokens := words line
    let (id,terms) ← match tokens with
      | "c" :: "p" :: "weight" :: x :: ws => do
        let l ← x.toInt?
        guard (l != 0)
        pure (some l,ws)
      | "c" :: "MUST" :: "MULTIPLY" :: "BY" :: ws => some (none,ws)
      | _ => some (none,[])
    if terms.isEmpty then
      if tokens.take 3 == ["c","p","weight"] || tokens.take 4 == ["c","MUST","MULTIPLY","BY"] then none
      lines := lines.push line
      continue
    guard (terms.getLast? == some "0")
    let w ← parseWeight n (String.join terms.dropLast) laurent
    if let some x := id then
      maxId := max maxId x.natAbs
      if !prices.contains (-x) then
        let other := w.fold (fun q k a => put q k (-a)) (unit n)
        prices := prices.insert (-x) other
      prices := prices.insert x w
    else scale := w
  let .ok i := parseInput (String.intercalate "\n" lines.toList) | none
  guard (maxId ≤ i.vars)
  return ({i with weights := none},prices,scale)

def evaluate (i : Input) (g : BDNNF.Circuit) (prices : Prices) (scale one : Poly) : Option Poly := do
  let shown := i.shown
  let lit := fun x : Int => if inProj shown x.natAbs then prices.getD x one else one
  let mut values := #[( {} : Poly),one]
  let mut size := 0
  for node in g.nodes do
    let mut z := one
    match node with
    | .conj kids units free =>
      for k in kids do z ← times z values[k]!
      for l in units do z ← times z (lit l)
      for v in free do z ← times z (plus (lit v) (lit (-(v:Int))))
    | .choice arcs =>
      z := {}
      for (ls,k) in arcs do
        let mut w := values[k]!
        for x in ls do w ← times w (lit x)
        z := plus z w
    size := size+z.size
    guard (size ≤ 2000000)
    values := values.push z
  times scale values[g.root]!

def render (z : Poly) (laurent : Bool) : String := Id.run do
  let mut terms := #[]
  for (k,a) in z.toList do
    let mut t := toString a
    for j in [:k.size] do
      if k[j]! != 0 then
        t := t ++ (if laurent then "*z" else "*x") ++ toString j
        if k[j]! != 1 then t := t ++ "^" ++ toString k[j]!
    terms := terms.push t
  if terms.isEmpty then return "0"
  return (String.intercalate " + " (terms.qsort (· < ·)).toList).replace " + -" " - "

def run (src : String) (n : Nat) (laurent : Bool) (fuel : Nat) : Option (Nat × String) := do
  let (i,prices,scale) ← read src n laurent
  let g ← Shared.compileTrail i fuel
  let z ← evaluate i g prices scale (unit n)
  return (g.count,render z laurent)
end Direct.Polynomial
