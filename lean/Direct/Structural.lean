-- SPDX-License-Identifier: MIT
import Direct.Condition
import Direct.Relations
import Direct.ProjectionRange
import Direct.Project
import Direct.Placement
import Direct.Sweep
import Direct.Control
import Direct.Affine
import Direct.Elimination
import Direct.Finite
import Direct.Circuit
import Direct.Coverage
import Direct.DecisionDiagram
import Direct.CubeSearch
import Direct.Settings
import Direct.Symmetry
import Direct.Dynamic
import Direct.Prefix
import Direct.Algebraic
import Direct.DomainDP
import Direct.Extensions

namespace Direct.Portfolio
open Certify

abbrev Solver := Input → Nat → Option Answer

def general (i : Input) (k : Nat) := (Shared.run i k).map Prod.fst

def specialized : List (String × Solver) := [
  ("affine",Affine.run), ("hamming",ProjectionRange.runWith true), ("control",Control.run), ("placement",Placement.run), ("relations",Relations.run), ("symmetry",Symmetry.run), ("comparison",Relations.comparisons), ("tables",Tables.run), ("coverage",Coverage.run),
  ("circuit",Circuit.run), ("finite",Finite.run), ("bdd",DecisionDiagram.run),
  ("sweep",Sweep.run), ("threshold",ProjectionRange.runWith false), ("condition",Condition.run), ("residual",Tables.extended), ("project",Project.run), ("joins",Join.run), ("domain",DomainDP.run), ("add",Algebraic.run)] ++ Extensions.solvers

end Direct.Portfolio
