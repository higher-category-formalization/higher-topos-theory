module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandProductNull

/-!
# Vanishing of evaluated families in the Wieland tower

For the consecutive differentials in HTT Warning 7.2.2.31, the evaluation
of each boundary vanishes. Below the shift the evaluation carries no
information, so we use the strict zero condition on the realization.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- If the chosen coordinates evaluate to zero on a pointed input, their
product contracts relative to the chosen vertex after precomposition. -/
theorem relCylinder_of_eval_zero {X : SSet.{0}} {ι κ : Type}
    (x : X _⦋0⦌) (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t) (v : ∀ j, (freeOn d).grade (e j))
    (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
    (hq : ∀ j, RealizesAt x d t p hp A (e j) (v j) (q j))
    (hz : ∀ j, A.map (e j) (v j) = 0) :
    RelCylinder (.ofSimplex x) (p ≫ gemLift (fun j => e j - t) q) (SSet.const (gemPoint _)) := by
  have hpoint := realizes_gemLift_point d e t v q (fun j => (hq j).toRealizes)
  refine relCylinder_gem_zero_of_pointRep x _ _
    ((congrArg ((gemLift (fun j => e j - t) q).app _) hp).trans hpoint) ?_
  intro j
  rcases lt_or_ge (e j) t with hj | hj
  · apply (pointRep_eq_zero_iff _ _ _).2
    rw [Category.assoc, gemLift_projection, (hq j).low hj]
    exact RelCylinder.refl _ _
  · exact ((hq j).value hj).trans (congrFun (hz j) hj)

end HigherToposTheory.WielandTower
