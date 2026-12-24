module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter5.TruncatedPresheaves

/-!
Examples for HTT Remark 5.5.8.26.

The constant presheaf with value a space `X` is `k`-truncated exactly when `X` is. For a set with
two elements this gives a presheaf which is `0`-truncated and not `(-1)`-truncated.
-/

open CategoryTheory Opposite HigherToposTheory SSet
open scoped Simplicial

universe u

namespace TruncatedPresheavesExamples

noncomputable section

/-- The constant presheaf with value `X`. -/
def constantPresheaf (A : SSet.{u}) (X : KanCat.{u}) : (printedPresheaves A) _⦋0⦌ :=
  functionSpaceVertexEquiv _ _ (SSet.const (spaces.ofKan X))

/-- On a nonempty simplicial set, the constant presheaf with value `X` is `k`-truncated exactly
when the space `X` is. -/
theorem isTruncatedObject_constantPresheaf_iff {A : SSet.{u}} [Nonempty (A _⦋0⦌)] (X : KanCat.{u})
    (k : ℤ) : IsTruncatedObject k (constantPresheaf A X) ↔ IsHomotopyTruncated k X.obj := by
  have : X.obj.KanComplex := X.property
  have h (a : A _⦋0⦌) : (evalAtVertex (printedYonedaEvaluationVertex a) spaces.{u}).app (op ⦋0⦌)
      (constantPresheaf A X) = spaces.ofKan X := by
    rw [constantPresheaf, evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  rw [isTruncatedObject_printedPresheaves_iff, ← isTruncatedObject_spaces_iff]
  simp only [h]
  exact forall_const _

/-- The constant presheaf with two points is `0`-truncated and not `(-1)`-truncated. -/
theorem isTruncatedObject_twoPoints {A : SSet.{u}} [Nonempty (A _⦋0⦌)] :
    IsTruncatedObject 0 (constantPresheaf A (discreteKan (ULift.{u} Bool))) ∧
      ¬ IsTruncatedObject (-1) (constantPresheaf A (discreteKan (ULift.{u} Bool))) := by
  rw [isTruncatedObject_constantPresheaf_iff, isTruncatedObject_constantPresheaf_iff]
  refine ⟨isHomotopyTruncated_zero_const _, fun h ↦ ?_⟩
  have h' : Subsingleton (ZerothHomotopy |(discreteKan (ULift.{u} Bool)).obj|) := by
    simp only [IsHomotopyTruncated, show ¬ (-1 : ℤ) ≤ -2 by decide, ite_false] at h
    exact h.1 (by decide)
  have e := (π₀DiscreteKanEquiv (ULift.{u} Bool)).symm.trans
    (realizationComponentEquiv (discreteKan (ULift.{u} Bool)).obj)
  exact Bool.false_ne_true (congrArg ULift.down (e.injective (Subsingleton.elim (e ⟨false⟩) _)))

end

end TruncatedPresheavesExamples
