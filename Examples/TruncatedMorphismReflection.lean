module

import HigherToposTheory.Chapter6.TruncatedMorphismReflection
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter7.SheafLimits

/-!
# Equivalences of spaces form a reflective subcategory of `Fun(Δ¹, 𝒮)` (HTT Lemma 6.5.2.6)

The ∞-category of spaces `𝒮 = spaces` has finite limits (`admitsFiniteColimits_op_spaces`), so
target evaluation `Fun(Δ¹, 𝒮) ⟶ 𝒮` is a Cartesian fibration. The `n = -2` case of HTT
Lemma 6.5.2.6 then holds with no further input: the full subcategory of `Fun(Δ¹, 𝒮)` spanned by
the `(-2)`-truncated morphisms, that is, by the equivalences, is reflective. The constant arrow
at every space `d` lies in it, and the strict target fiber over `d` sees it as a final object.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace TruncatedMorphismReflectionExamples

/-- The ∞-category of spaces has pullbacks, so target evaluation is a Cartesian fibration. -/
theorem isCartesianFibration_arrowTarget_spaces :
    IsCartesianFibration (arrowEndpoint spaces.{0} 1) :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 admitsFiniteColimits_op_spaces _ p

/-- **HTT Lemma 6.5.2.6, reflectivity, `n = -2`, for spaces.** -/
theorem isReflectiveSubcategory_equivalences_spaces :
    IsReflectiveSubcategory (truncatedMorphismProperty (-2) spaces.{0}) :=
  isReflectiveSubcategory_truncatedMorphismProperty_neg_two isCartesianFibration_arrowTarget_spaces

/-- The constant arrow at any space `d` lies in the reflective subcategory. -/
example (d : spaces.{0} _⦋0⦌) :
    truncatedMorphismProperty (-2) spaces.{0} (SSet.HomotopyCategory.mk (constArrowVertex d)) :=
  isTruncatedMorphism_neg_two_constArrowVertex d

/-- In the strict target fiber over `d`, the constant arrow is a `(-2)`-truncated (final) object,
by the fiber criterion (HTT Remark 5.5.6.10). -/
example (d : spaces.{0} _⦋0⦌) :
    IsTruncatedObject (-2) (strictFiberVertex (arrowEndpoint spaces.{0} 1) (constArrowVertex d)
      (arrowEndpoint_constArrowVertex d 1)) :=
  (isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex (-2) _ _).1
    (isTruncatedMorphism_neg_two_constArrowVertex d)

/-- For every `k`, a reflector into the `k`-truncated objects of each fiber `𝒮^{/d}` yields one
into the `k`-truncated morphisms of `𝒮`. -/
example (k : ℤ)
    (hfib : ∀ d : spaces.{0} _⦋0⦌, IsReflectiveSubcategory (truncatedObjectProperty k
      (pullback (arrowEndpoint spaces.{0} 1) (SSet.const d : (Δ[0] : SSet.{1}) ⟶ spaces.{0})))) :
    IsReflectiveSubcategory (truncatedMorphismProperty k spaces.{0}) :=
  isReflectiveSubcategory_truncatedMorphismProperty isCartesianFibration_arrowTarget_spaces k hfib

end TruncatedMorphismReflectionExamples
