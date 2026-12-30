import Direct.Jump

namespace Direct.Distill
open Learn
structure Result where
  pool : Array Conflict
  used : Nat := 0
  inspected : Nat := 0
  shortened : Nat := 0
  removed : Nat := 0
deriving Inhabited, Repr

def scan (s : Jump.State) (row : Jump.Row) (fuel : Nat) :
    Option (Jump.Row × Nat) := do
  let mut t := { s with left := fuel }
  let mut keep := []
  for x in row do
    guard (t.left > 0 && x != 0 && x.natAbs < t.values.size)
    t := { t with left := t.left-1 }
    let old := t.values[x.natAbs]!
    if old == -x then continue
    keep := x :: keep
    if old == x then break
    t ← Jump.propagate (Jump.enqueue t (-x) none)
    if t.bad.isSome then break
  return (keep.reverse,t.left)

def run (n : Nat) (base : List Jump.Row) (pool : Array Conflict) (fuel : Nat) : Result := Id.run do
  let start : Result := { pool }
  if fuel == 0 || pool.isEmpty then return start
  let rows := base ++ pool.toList.map (·.clause)
  let some root := (Jump.setup n rows fuel).bind Jump.propagate |
    return { start with used := fuel }
  if root.bad.isSome then return { start with used := fuel-root.left }
  let mut out := { start with used := fuel-root.left }
  for j in [:pool.size] do
    let idx := pool.size-1-j
    let c := pool[idx]!
    if c.clause.length < 2 then continue
    let some (a,left) := scan root c.clause (fuel-out.used) |
      return { out with used := fuel }
    let some (b,rest) := scan root a.reverse left |
      return { out with used := fuel }
    let clause := b.reverse
    let diff := c.clause.length-clause.length
    let next : Conflict := ⟨clause,0,min c.lbd clause.length⟩
    out := { out with
      pool := if diff == 0 then out.pool else out.pool.set! idx next
      used := fuel-rest
      inspected := out.inspected+1
      shortened := out.shortened + (if diff > 0 then 1 else 0)
      removed := out.removed+diff }
  return out
end Direct.Distill
