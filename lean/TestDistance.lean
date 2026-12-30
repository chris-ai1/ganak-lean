-- SPDX-License-Identifier: MIT
import Direct.Distance
import Direct.Precheck
open Direct Certify Search Precheck

def signedBits (n center : Nat) : Array Int :=
  (Array.range n).map fun j => if center.testBit j then -(Int.ofNat (j+1)) else Int.ofNat (j+1)

def copies (n center : Nat) : Rows := Id.run do
  let mut rows := []
  let xs := signedBits n center
  for j in [:n] do
    let d := Int.ofNat (n+j+1)
    rows := [d,-xs[j]!] :: [-d,xs[j]!] :: rows
  return rows

def atMostTwo (n : Nat) : Rows := Id.run do
  let mut rows := []
  for a in [1:n+1] do
    for b in [a+1:n+1] do
      for c in [b+1:n+1] do
        rows := [-(Int.ofNat (n+a)),-(Int.ofNat (n+b)),-(Int.ofNat (n+c))] :: rows
  return rows

def thresholdRows (n center : Nat) : Rows := Id.run do
  let xs := signedBits n center
  let h := Int.ofNat (n+1)
  let mut rows := [[h,h+1]]
  -- h iff at least two signed bits are true. A hidden witness has
  -- two choices when h holds, and one choice when h is false.
  for j in [:n] do
    rows := (-h :: xs.toList.erase xs[j]!) :: rows
    for k in [j+1:n] do rows := [h,-xs[j]!,-xs[k]!] :: rows
  return rows

def visibleInput (n m : Nat) (rs : Rows) (seed : Nat) : Input :=
  { make m rs seed with proj := some ((List.range n).map (·+1)) }

def main : IO Unit := do
  let fuel := 300000000
  for size in [1,17,63,64] do
    let mask := 2^size-1
    let mut columns := #[0]
    for j in [:6] do
      let mut col := 0
      for k in [:size] do
        if k.testBit j then col := col + 2^k
      columns := columns.push col
    for support in [0,5,37,63] do
      for center in [0,23,63] do
        for bound in [:8] do
          let got := Distance.packedHits columns mask ⟨support,center,bound,[]⟩
          let mut want := 0
          for k in [:size] do
            let mut hits := 0
            for j in [:6] do
              if support.testBit j && k.testBit j != center.testBit j then hits := hits+1
            if hits ≥ bound then want := want+2^k
          if got != want then throw <| IO.userError s!"lane {size} {support} {center} {bound}"
  for c in [:16] do
    let rs := copies 4 c ++ atMostTwo 4 ++ [[-5,9],[6,-10],[9,10]]
    let i := visibleInput 4 10 rs c
    let h := Distance.solve i fuel (some .hamming)
    check i (h.map Prod.fst) s!"center {c}"
    let j := visibleInput 6 8 (thresholdRows 6 c) c
    let t := Distance.solve j fuel (some .threshold)
    check j (t.map Prod.fst) s!"threshold {c}"
  let n := 20
  let c := 0x7abcd
  let ball := visibleInput n (2*n) (copies n c ++ atMostTwo n) 0
  let some (a,t) := Distance.solve ball fuel (some .hamming) | throw <| IO.userError "packed"
  unless a.models == 211 && a.projections == 211 do throw <| IO.userError s!"bad ball {repr a} {t}"
  IO.println t
  let cut := visibleInput 48 50 (thresholdRows 48 0xabcdef) 0
  let some (a,t) := Distance.solve cut fuel (some .threshold) | throw <| IO.userError "cut"
  unless a.models == 2^49-49 && a.projections == 2^48 do throw <| IO.userError s!"bad cut {repr a} {t}"
  IO.println t
  let heads := gate 9 1 (-2) ++ gate 10 3 4 ++ gate 11 9 10 ++ gate 12 5 6 ++ [[11,12],[12,-7]]
  let i := visibleInput 8 12 heads 13
  check i ((Distance.solve i fuel (some .exposed)).map Prod.fst) "exposed"
  -- Two implications are required to treat a bit as a signed alias.
  let oneWay := visibleInput 2 4 [[1,3],[2,4],[-3,-4]] 1
  let aliases := Distance.aliasMap ⟨oneWay.shown,none⟩ [[1,3],[2,4],[-3,-4]]
  unless aliases.isEmpty do throw <| IO.userError "one-sided alias"
  check oneWay ((Distance.solve oneWay fuel (some .hamming)).map Prod.fst) "one-sided Horn"
  let guarded := [[9]] ++ (copies 4 11).map (fun c => -9 :: c) ++ atMostTwo 4
  let i := visibleInput 4 9 guarded 27
  check i ((Distance.solve i fuel (some .hamming)).map Prod.fst) "guarded alias"
  -- (a OR c) AND (b OR c) is unate but not a threshold on its support.
  let near := visibleInput 3 4 [[1,3],[2,3]] 15
  if (Distance.solve near fuel (some .threshold)).isSome then throw <| IO.userError "unequal paths"
  check near ((Distance.solve near fuel (some .hamming)).map Prod.fst) "near threshold"
  -- XOR has no signed k-of-n certificate. Small budgets and a domain
  -- above ten million candidates must also decline without truncation.
  let parity := visibleInput 2 3 [[1,2],[-1,-2]] 0
  if (Distance.solve parity fuel (some .threshold)).isSome then throw <| IO.userError "false threshold"
  let big := visibleInput 40 41 [((List.range 40).map (fun j => Int.ofNat (j+1)))] 0
  if (Distance.solve big fuel (some .hamming)).isSome then throw <| IO.userError "candidate cap"
  if (Distance.run cut 1).isSome then throw <| IO.userError "fuel"
  let mut accepted := 0
  for s in [:200] do
    let j := make 7 (randomRows 7 (next s)) s
    if let some z := Distance.run j fuel then
      accepted := accepted+1
      check j (some z) s!"random {s}"
  unless accepted > 40 do throw <| IO.userError s!"few accepted {accepted}"
  IO.println s!"distance 16 centers, 16 threshold tests, {accepted}/200 random"
