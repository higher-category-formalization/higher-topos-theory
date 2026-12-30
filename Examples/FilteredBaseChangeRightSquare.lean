module

import HigherToposTheory.Chapter2.InitialFinalObjects
import HigherToposTheory.Chapter6.CartesianSectionsGeometricDetection
import HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import HigherToposTheory.Chapter7.FilteredBaseChangeRightSquare

/-!
# A filtered index without finite colimits for HTT Remark 7.3.1.5

`ProperFilteredColimits` proves that the base-change rectangle of HTT Remark 7.3.1.5 is Cartesian
when the index admits finite colimits. `FilteredBaseChangeRightSquare` removes that hypothesis.
This file checks the new theorems on an index the earlier ones do not cover: the nerve of the
integers. It is filtered, but it has no initial object, so it does not admit finite colimits.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.FilteredDiagonalBaseChange
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.FunctorToposLimitProduct
open scoped Simplicial

namespace HigherToposTheory.Examples.FilteredBaseChangeRightSquare

noncomputable section

universe u

/-- The integers, placed in `Type (u + 1)`. -/
abbrev IntIndex : Type (u + 1) := ULift.{u + 1} ℤ

instance : FunctorToTypes.Small.{u} (nerve IntIndex.{u}) :=
  ContinuousOrdinalDiagrams.small_nerve.{u + 1, u} IntIndex.{u}

/-- The nerve of the integers is filtered. -/
theorem isFiltered_nerve_int : IsFiltered (nerve IntIndex.{u}) :=
  isFiltered_nerve_of_isDirected IntIndex.{u}

/-- The nerve of the integers has no initial object, so it does not admit finite colimits. -/
theorem not_isInitial_nerve_int (x : (nerve IntIndex.{u}) _⦋0⦌) :
    ¬ LeanFormalizations.Quasicategories.IsInitial (nerve IntIndex.{u}) x := by
  obtain ⟨n, rfl⟩ := (nerveEquiv (C := IntIndex.{u})).symm.surjective x
  rw [isInitial_nerve_iff_nonempty_isInitial]
  rintro ⟨h⟩
  have hle : n ≤ ULift.up (n.down - 1) := leOfHom (h.to (ULift.up (n.down - 1)))
  have : n.down ≤ n.down - 1 := hle
  omega

/-- The base-change rectangle of HTT Remark 7.3.1.5 over the integers is Cartesian, for every
geometric morphism. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      squareTopEdge (rightSquareInclusion ≫ R) =
        geometricMorphismEdge (limitGeometricMorphism p.sourceTopos (nerve IntIndex.{u})) ∧
      rectangleRightEdge R = geometricMorphismEdge p ∧ IsCartesianRectangle R := by
  obtain ⟨R, -, -, -, -, hRT, -, hRR, hCart, -⟩ :=
    exists_cartesianFilteredBaseChangeRectangle isFiltered_nerve_int.{u} p
  exact ⟨R, hRT, hRR, hCart⟩

/-- Every square in `rTop` with the edges of the right square over the integers is a pullback
square. No filteredness is used. -/
example {X Y : SSet.{u + 1}} (p : GeometricMorphism.{u, u + 1} X Y)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hT : squareTopEdge σ =
      geometricMorphismEdge (limitGeometricMorphism p.sourceTopos (nerve IntIndex.{u})))
    (hB : squareBottomEdge σ =
      geometricMorphismEdge (limitGeometricMorphism p.targetTopos (nerve IntIndex.{u})))
    (hL : squareLeftEdge σ =
      geometricMorphismEdge (functorGeometricMorphism p (nerve IntIndex.{u})))
    (hR : squareRightEdge σ = geometricMorphismEdge p) : IsPullbackSquare σ :=
  isPullbackSquare_filteredBaseChange_rightSquare p σ hT hB hL hR

end

end HigherToposTheory.Examples.FilteredBaseChangeRightSquare
