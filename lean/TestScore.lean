-- SPDX-License-Identifier: MIT
import Direct.Score
open Direct
def main : IO Unit := do
  let rows : Search.Rows := [[1,2],[2,3],[-1,2,3]]
  let inc := Search.incidence rows
  let some t := Trail.setup 3 rows 10000 | throw (IO.userError "initialization")
  let p : Indexed.Part := ⟨[1,2,3],Indexed.prepare rows⟩
  let all : Search.Config := ⟨none,none⟩
  let shown : Search.Config := ⟨some #[false,false,false,true],none⟩
  unless (Score.pick all p t #[] inc Score.live).natAbs == 2 do throw (IO.userError "live degree")
  unless (Score.pick all p t #[0,10000] inc {}).natAbs == 1 do throw (IO.userError "rank")
  unless (Score.pick shown p t #[0,10000] inc {}).natAbs == 3 do throw (IO.userError "hidden priority")
  unless Score.decayed 100 2 50 == 25 do throw (IO.userError "decay")
  IO.println "score checks passed"

