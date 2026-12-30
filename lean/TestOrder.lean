-- SPDX-License-Identifier: MIT
import Direct.Order
open Direct

/-- Independent min-fill oracle on the adjacency matrix. -/
def verify (n : Nat) (rows : Search.Rows) : IO Unit := do
  let some e := Order.eliminate n rows 1000000 | throw (IO.userError "declined")
  let mut edges := Array.replicate ((n+1)*(n+1)) false
  let slot := fun x y => x*(n+1)+y
  let mut active := Array.replicate (n+1) false
  for r in rows do
    for x in r do
      active := active.set! x.natAbs true
      for y in r do
        if x != y then edges := edges.set! (slot x.natAbs y.natAbs) true
  let vs := (List.range n).map (·+1)
  let mut width := 0
  for pick in e.order do
    let mut best := 0
    let mut cost := 0
    let mut ns := []
    for v in vs do
      if !active[v]! then continue
      let adj := vs.filter fun u => active[u]! && edges[slot v u]!
      let mut missing := 0
      for a in adj do
        for b in adj do
          if a < b && !edges[slot a b]! then missing := missing+1
      let score := missing*(n+1)+adj.length
      if best == 0 || score < cost then
        cost := score
        best := v
        ns := adj
    unless best == pick do throw (IO.userError "nonminimum fill")
    width := max width ns.length
    active := active.set! best false
    for a in ns do
      for b in ns do
        if a != b then edges := edges.set! (slot a b) true
  unless width == e.width && !active.contains true do throw (IO.userError "width")
  if e.order.isEmpty then return
  let some rs := Order.plan n rows 1000000 | throw (IO.userError "plan declined")
  unless rs.size == n+1 && rs[0]! == 0 && e.order.all (fun v => rs[v]! > 0) do
    throw (IO.userError "rank coverage")

def main : IO Unit := do
  let mut edges : Array (List Int) := #[]
  for a in [1:6] do
    for b in [1:a] do edges := edges.push [(a:Int),-(b:Int)]
  for m in [:1024] do
    verify 5 (((List.range 10).filter m.testBit).map fun j => edges[j]!)
  let rows := (List.range 63).map fun j => [(Int.ofNat j)+1,(Int.ofNat j)+2]
  let some r := Order.frontier 64 rows 100000 | throw (IO.userError "frontier")
  unless r[1]! > r[32]! || r[64]! > r[32]! do throw (IO.userError "endpoint")
  IO.println "1024 min-fill oracles and path frontier passed"

