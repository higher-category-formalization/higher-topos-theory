module

import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import HigherToposTheory.Chapter5.CovariantLimitRestriction
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.Idempotents
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Extending a cone from a small model
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.CovariantLimitRestriction
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private theorem exists_identityCone_of_categoricalEquivalence {J X : SSet.{u}}
    [X.Quasicategory] (j : J ⟶ X) (hj : categoricalEquivalences j)
    (r : simplicialLeftCone J ⟶ X) (hr : simplicialLeftConeDiagram.app J ≫ r = j) :
    ∃ q : simplicialLeftCone X ⟶ X, simplicialLeftConeDiagram.app X ≫ q = 𝟙 X ∧
      simplicialLeftConePoint.app X ≫ q = simplicialLeftConePoint.app J ≫ r := by
  let a := simplicialLeftConePoint.app J ≫ r
  let p := simplicialUndercategoryProjection a
  let e := simplicialUndercategoryHomEquiv a J
  have hPair : simplicialJoinInl (Δ[0] : SSet.{u}) J ≫ r = a := rfl
  let s := e.symm ⟨r, hPair⟩
  have hs : s ≫ p = j := by
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hr
  let m : Over.mk (j ≫ 𝟙 X) ⟶ Over.mk (𝟙 X) := Over.homMk j rfl
  have hCov : covariantHEquivalences X m :=
    covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hj
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection a)
  have hm := (covariantHEquivalences_iff_isSectionEquivalence m).1 hCov
  have hRes := (isSectionEquivalence_homMk_iff j (𝟙 X)).1 hm p hp
  obtain ⟨g, _, _⟩ := hRes
  let s₀ := (PointwiseKanExtension.strictSectionVertexEquiv p (j ≫ 𝟙 X)).symm
    ⟨s, hs.trans (Category.comp_id j).symm⟩
  let t := PointwiseKanExtension.strictSectionVertexEquiv p (𝟙 X)
    (g.app (op ⦋0⦌) s₀)
  let z := simplicialUndercategoryHomEquiv a X t.val
  refine ⟨z.val, ?_, z.property⟩
  have h := t.property
  rw [simplicialUndercategoryProjection_homEquiv] at h
  exact h

end
end HigherToposTheory.PresentableCorepresentability
