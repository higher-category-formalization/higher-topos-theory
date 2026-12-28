module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandShiftedPullback
import HigherToposTheory.Chapter7.BrownGitlerDetection

/-!
# Restricting free evaluations along the initial comparison

For HTT Warning 7.2.2.31, the coordinate readings of the comparison map
determine the pullback of every free operation on the initial product.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

/-- Pulling back the identity evaluation gives the evaluation read by the comparison map. -/
theorem evaluation_restriction {Z : SSet.{0}} (z : Z _⦋0⦌) {ι : Type} (d : ι → ℕ) (t : ℕ)
    (hz : (pointedSquares z).Adem)
    (hy : (pointedSquares (gemPoint (fun i => d i - t))).Adem)
    (j : Z ⟶ gem (fun i => d i - t)) (hj : j.app _ z = gemPoint _)
    (A : (freeOn d).Hom (shiftedModule (pointedSquares (gemPoint (fun i => d i - t))) t hy))
    (E : (freeOn d).Hom (shiftedModule (pointedSquares z) t hz))
    (ha : ReadsPoint (gemPoint (fun i => d i - t)) d t (𝟙 _) rfl A)
    (he : ReadsPoint z d t j hj E) :
    ∀ k a, (shiftedPullback (RelativeMorphism.ofSimplex₀ j z (gemPoint _) hj) t hz hy).map k
      (A.map k a) = E.map k a := by
  let J := RelativeMorphism.ofSimplex₀ j z (gemPoint _) hj
  refine free_ext d _ (BrownGitler.precomp A (shiftedPullback J t hz hy)) E ?_
  intro i
  funext hi
  exact (congrArg (pointPullLinear J (d i - t)) (ha i hi).symm).trans (he i hi)

end HigherToposTheory.WielandTower
