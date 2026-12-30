import Certify.Parse
import Std.Data.HashMap
instance : Inhabited Certify.Gauss := ⟨.zero⟩
namespace Direct
export Std (HashMap)
structure Answer where
  models : Nat
  projections : Nat
  numerator : Certify.Gauss
  denominator : Nat
deriving Repr
instance : Inhabited Answer := ⟨⟨0,0,.zero,1⟩⟩
end Direct
