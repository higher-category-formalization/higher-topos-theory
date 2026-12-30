module

import HigherToposTheory

open CategoryTheory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Tests

/-! The root import exposes the definitions of the arrow classes, of `O^n` and `O^(n)` and of
fiber finality. -/

example {X : SSet.{0}} [X.Quasicategory] (n : ℕ∞) (f : (Δ[1] : SSet.{0}) ⟶ X) :
    f ∈ truncatedArrows X n ↔ ∀ m : ℕ, (m : ℕ∞) = n →
      IsTruncatedMorphism ((m : ℤ) - 2) (Edge.mk' (SSet.yonedaEquiv f)) :=
  Iff.rfl

example {X : SSet.{0}} [X.Quasicategory] (n : ℕ∞) :
    truncatedArrowFullSubcategory X n = arrowClassFullSubcategory (truncatedArrows X n) ∧
      truncatedArrowPullbackSubcategory X n = arrowClassPullbackSubcategory (truncatedArrows X n) :=
  ⟨rfl, rfl⟩

example {X : SSet.{0}} [X.Quasicategory] (x : ((ihom (Δ[1] : SSet.{0})).obj X) _⦋0⦌) :
    IsFiberFinal (arrowEndpoint X 1) x ↔ IsFinal _ (strictFiberVertex (arrowEndpoint X 1) x rfl) :=
  Iff.rfl

/-- Numerals need no cast arithmetic: `n = 2` is the class of `0`-truncated arrows. -/
example {X : SSet.{0}} [X.Quasicategory] (f : (Δ[1] : SSet.{0}) ⟶ X) :
    f ∈ truncatedArrows X 2 ↔ IsTruncatedMorphism 0 (Edge.mk' (SSet.yonedaEquiv f)) := by
  simp

example {X : SSet.{0}} [X.Quasicategory] :
    fiberFinalProjection (arrowEndpoint X 1) =
      (fiberFinalSubcomplex (arrowEndpoint X 1)).ι ≫ arrowEndpoint X 1 :=
  rfl

end HigherToposTheory.Tests

/-! The root import resolves the new names. -/

example : List Lean.Name :=
  [ ``HigherToposTheory.IsFiberFinal
  , ``HigherToposTheory.isFiberFinal_iff
  , ``HigherToposTheory.fiberFinalSubcomplex
  , ``HigherToposTheory.mem_fiberFinalSubcomplex_zero
  , ``HigherToposTheory.fiberFinalProjection
  , ``HigherToposTheory.isFiberInitial_op_iff
  , ``HigherToposTheory.fiberFinalSubcomplex_op
  , ``HigherToposTheory.IsCocartesianFibration.trivialKanFibrations_fiberFinalProjection
  , ``HigherToposTheory.IsCocartesianFibration.mem_fiberFinalSubcomplex_zero_iff_isHFinal
  , ``HigherToposTheory.isTruncatedMorphism_arrowVertexEdge_iff
  , ``HigherToposTheory.truncatedArrows
  , ``HigherToposTheory.mem_truncatedArrows_coe
  , ``HigherToposTheory.mem_truncatedArrows_ofNat
  , ``HigherToposTheory.truncatedArrows_top
  , ``HigherToposTheory.mem_truncatedArrows_zero_iff
  , ``HigherToposTheory.mem_truncatedArrows_one_iff
  , ``HigherToposTheory.truncatedArrows_mono
  , ``HigherToposTheory.arrowVertexEquiv_mem_truncatedArrows_iff
  , ``HigherToposTheory.isPullbackStableArrowClass_truncatedArrows
  , ``HigherToposTheory.truncatedArrowFullSubcategory
  , ``HigherToposTheory.truncatedArrowPullbackSubcategory
  , ``HigherToposTheory.mem_truncatedArrowFullSubcategory_zero
  , ``HigherToposTheory.mem_truncatedArrowFullSubcategory_coe_zero
  , ``HigherToposTheory.truncatedArrowFullSubcategory_top
  , ``HigherToposTheory.mem_truncatedArrowPullbackSubcategory_zero
  , ``HigherToposTheory.mem_truncatedArrowPullbackSubcategory_iff
  , ``HigherToposTheory.isCartesianFibration_truncatedArrowTarget
  , ``HigherToposTheory.isRightFibration_truncatedArrowPullbackTarget
  , ``HigherToposTheory.mem_truncatedArrowFullSubcategory_zero_iff_isFiberFinal
  , ``HigherToposTheory.truncatedArrowFullSubcategory_zero_eq_fiberFinalSubcomplex
  , ``HigherToposTheory.trivialKanFibrations_truncatedArrowTarget_zero
  ]
