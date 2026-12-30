-- SPDX-License-Identifier: MIT
import Direct.Indexed
open Direct
def main : IO Unit := do
  let rows : Search.Rows := [[1,2],[-1,3],[2,-3,4],[-4,5],[5,6,-2],[7,8]]
  let root := Indexed.prepare rows
  for mode in [Indexed.Mode.full,.binary,.intact] do
    let mut seen : Lean.HashMap Cache.Key Cache.Key := {}
    for m in [:3^8] do
      let mut t : Search.Trail := {}
      for v in [1:9] do
        let d := m/3^(v-1)%3
        if d != 0 then t := t.insert v (d == 2)
      let p := Indexed.restrict root t
      unless p.rows == Search.restrictRows rows t do throw (IO.userError "residual")
      if p.rows.any List.isEmpty then continue
      let parts := Indexed.components ⟨none,none⟩ p (Search.incidence p.rows)
      let mut union := []
      for part in parts do
        let r := part.problem.rows
        let k := Indexed.key part.problem (Search.incidence r) mode
        let exact := Cache.pack r
        if let some prev := seen.find? k then
          unless prev == exact do throw (IO.userError "aliased residual")
        seen := seen.insert k exact
        union := r ++ union
      unless Cache.pack union == Cache.pack p.rows do throw (IO.userError "missing component")
    IO.println s!"{repr mode} passed, {seen.size} distinct components"

