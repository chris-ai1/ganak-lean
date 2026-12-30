-- SPDX-License-Identifier: MIT
import Direct.ComponentSearch

namespace Direct.Portfolio
open Certify

/-- Use a fixed allocation for each unsuccessful structural route.
A successful component count includes its original scale and free variables. -/
def direct (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let cap := min 5000000 (fuel/specialized.length)
  for (name,solve) in specialized do
    if let some a := solve i cap then return (a,name)
  none

def compose (i : Input) (fuel : Nat) : Option Answer :=
  let localCount : Solver := fun j k => (direct j (k/2)).map Prod.fst <|> general j (k-k/2)
  Remainder.run i fuel localCount general

def auto (i : Input) (fuel : Nat) : Option (Answer × String) := do
  let cap := min 35000000 (fuel/4)
  if let some a := direct i cap then return a
  let mix := min 20000000 ((fuel-cap)/8)
  if let some a := compose i mix then return (a,"compose")
  let left := fuel-cap-mix
  let reserve := left/4
  if let some a := general i (left-reserve) then return (a,"shared")
  let extra := reserve/5
  if let some a := ComponentSearch.run i extra then return (a,"dispatch")
  if let some a := Prefix.run i extra then return (a,"prefix")
  if let some a := Dynamic.harvest i extra then return (a,"harvest")
  let reserve := reserve-3*extra
  if let some a := Settings.hybrid i (reserve/2) then return (a,"hybrid")
  return (← Search.run i (reserve-reserve/2),"plain")
end Direct.Portfolio
