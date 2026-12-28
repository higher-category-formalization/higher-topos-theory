module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Restricting a realization along the initial Wieland comparison

For HTT Warning 7.2.2.31, the same coordinate map realizes an operation
on the universal product and on a pointed target reading its pullback.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

/-- Restrict a realization at the identity without changing its representative. -/
theorem realization_restriction {Z : SSet.{0}} (z : Z _⦋0⦌) {ι : Type} (d : ι → ℕ) (t : ℕ)
    (hz : (pointedSquares z).Adem)
    (hy : (pointedSquares (gemPoint (fun i => d i - t))).Adem)
    (j : Z ⟶ gem (fun i => d i - t)) (hj : j.app _ z = gemPoint _)
    (A : (freeOn d).Hom (shiftedModule (pointedSquares (gemPoint (fun i => d i - t))) t hy))
    (E : (freeOn d).Hom (shiftedModule (pointedSquares z) t hz))
    (h : ∀ k a, (shiftedPullback (RelativeMorphism.ofSimplex₀ j z (gemPoint _) hj) t hz hy).map k
      (A.map k a) = E.map k a)
    {k : ℕ} {a : (freeOn d).grade k} {q : gem (fun i => d i - t) ⟶ EM (k - t)}
    (hq : RealizesAt (gemPoint (fun i => d i - t)) d t (𝟙 _) rfl A k a q) :
    RealizesAt z d t j hj E k a q where
  toRealizes := hq.toRealizes
  low := hq.low
  value hk := by
    let J := RelativeMorphism.ofSimplex₀ j z (gemPoint _) hj
    exact (congrArg (pointPullLinear J (k - t)) (hq.value hk)).trans
      ((shiftedPullback_apply J t hz hy k (A.map k a) hk).symm.trans (congrFun (h k a) hk))

end HigherToposTheory.WielandTower
