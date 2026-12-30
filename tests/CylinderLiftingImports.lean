module

import HigherToposTheory.Chapter3.CylinderLifting
import HigherToposTheory.Chapter3.MarkedInducedPrism

/-!
Import checks for the cylinder lifts of HTT Propositions 3.1.1.6 and 3.1.2.3.
-/

open CategoryTheory MonoidalCategory HigherToposTheory
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace CylinderLiftingImportTests

-- The hypotheses of both lifts can be stated from these imports.
example {A Y X : SSet.{u}} (p : Y ⟶ X) (a : A ⟶ Y) (b : (Δ[1] : SSet.{u}) ⊗ A ⟶ X) : Prop :=
  (IsCartesianFibration p ∧ leftCylinderEndpoint 1 A ≫ b = a ≫ p) ∨
    (IsCocartesianFibration p ∧ leftCylinderEndpoint 0 A ≫ b = a ≫ p)

example : List Lean.Name := [
  ``HigherToposTheory.exists_leftCylinderLift_one_of_isCartesianFibration,
  ``HigherToposTheory.exists_leftCylinderLift_zero_of_isCocartesianFibration,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_terminalEndpoint]

end CylinderLiftingImportTests
