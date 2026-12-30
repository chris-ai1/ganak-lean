-- SPDX-License-Identifier: MIT
import Direct.Transfer
open Direct Anchor Transfer

/-- Fill one column at a time, assigning each available label to a
different row. No graph decompositions or symmetry reductions. -/
partial def brute (g used : Vec) (col row available : Nat) : Nat := Id.run do
  if col == g.size then return 1
  if row == used.size then
    if col+1 == g.size then return 1
    return brute g used (col+1) 0 g[col+1]!
  let mut total := 0
  for i in [:g.size] do
    if !available.testBit i || used[row]!.testBit i then continue
    let next := used.modify row (· ||| 2^i)
    total := total+brute g next col (row+1) (available ^^^ 2^i)
  return total

/-- The first coordinate chosen as label separates the two clues into
nonadjacent cells. A different, equally verified product axis joins them. -/
def axisTrial (compact : Bool) : Certify.Input := Id.run do
  let v := fun i j a => 1+(i*3+j)*3+a
  let mut rows : Array (List Certify.Lit) := #[]
  for i in [:3] do
    for j in [:3] do
      let col := (Array.range 3).map fun a => v a i j
      let row := (Array.range 3).map fun a => v i a j
      let cell := (Array.range 3).map fun a => v i j a
      for c in #[col,row,cell] do
        if !compact || c != cell then rows := rows.push (c.toList.map fun x => ⟨x,true⟩)
        if !compact || c == cell then
          for x in c do
            for y in c do
              if x < y then rows := rows.push [⟨x,false⟩,⟨y,false⟩]
  rows := rows.push [⟨v 0 0 0,true⟩]
  rows := rows.push [⟨v 0 1 1,true⟩]
  return {vars := 27,cnf := rows.toList}

def main : IO Unit := do
  let mut checked := 0
  for q in [2:6] do
    for mask in [1:2^q] do
      let d := pop mask
      if d > 4 then continue
      let g := (Array.range q).map fun i =>
        ((mask <<< i) ||| (mask >>> (q-i))) &&& full q
      let want := brute g (Array.replicate d 0) 0 0 g[0]!
      let some (z,w) := (plain g).run {left := 10000000} | throw <| IO.userError "declined"
      let some (u,_) := (plain g.reverse).run w | throw <| IO.userError "declined reversed"
      unless z == want && u == want do throw <| IO.userError s!"{g} got {z}, {u} vs {want}"
      checked := checked+1
  unless ((plain #[7,7,7]).run {left := 0}).isNone do throw <| IO.userError "fuel"
  let mut cnf := #[]
  for i in [:9] do
    cnf := cnf.push ((List.range 3).map fun a => (⟨1+i*3+a,true⟩ : Certify.Lit))
    for j in [:i] do
      if i/3 == j/3 || i%3 == j%3 then
        for a in [:3] do cnf := cnf.push [⟨1+i*3+a,false⟩,⟨1+j*3+a,false⟩]
  let input : Certify.Input := {vars := 27,cnf := cnf.toList}
  let some (a,info) := Transfer.count input 1000000 | throw <| IO.userError "Latin decline"
  unless a.models == 12 do throw <| IO.userError s!"3x3 Latin count {a.models}"
  IO.println info
  for compact in [false,true] do
    let i := axisTrial compact
    let some (some first,_) := (Anchor.decode i).run {left := 1000000} |
      throw <| IO.userError "missing first product"
    if distinctPins first then throw <| IO.userError "test did not exercise an alternate axis"
    let some (a,info) := Transfer.count i 1000000 |
      throw <| IO.userError "alternate axis was not tried"
    unless a.models == 2 do throw <| IO.userError s!"alternate axis count {a.models}"
    IO.println info
  IO.println s!"Transfer passed {checked} exhaustive matching comparisons and reversed columns"
