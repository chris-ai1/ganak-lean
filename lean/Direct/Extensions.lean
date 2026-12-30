-- SPDX-License-Identifier: MIT
import Direct.Obligations
import Direct.Selectors
import Direct.Quadratic
import Direct.Separator
import Direct.Moments
import Direct.Hulls
import Direct.Distance
import Direct.Transfer
import Direct.Anchor
import Direct.Words
import Direct.WholeLabels
import Direct.Determined
import Direct.Cofactors

namespace Direct.Extensions
open Certify

structure Route where
  name : String
  trace : String
  count : Input → Nat → Option (Answer × String)

def routes : List Route := [
  ⟨"determined","determinedtrace",Determined.count⟩,
  ⟨"labels","labeltrace",WholeLabels.count⟩,
  ⟨"words","wordtrace",Words.count⟩,
  ⟨"anchor","anchortrace",Anchor.count⟩,
  ⟨"transfer","transfertrace",Transfer.count⟩,
  ⟨"distance","distancetrace",Distance.count⟩,
  ⟨"hulls","hulltrace",Hulls.count⟩,
  ⟨"moments","momenttrace",Moments.count⟩,
  ⟨"selectors","selectortrace",Selectors.count⟩,
  ⟨"requests","requesttrace",Obligations.count⟩,
  ⟨"separator","septrace",Separator.count⟩,
  ⟨"quadratic","quadtrace",Quadratic.count⟩,
  ⟨"cofactors","cofactortrace",Cofactors.count⟩,
  ⟨"common","commontrace",Common.count⟩]

def modes := String.intercalate "|" (routes.flatMap fun r => [r.name,r.trace])

def solvers : List (String × (Input → Nat → Option Answer)) :=
  routes.map fun r => (r.name, fun i k => (r.count i k).map Prod.fst)
end Direct.Extensions
