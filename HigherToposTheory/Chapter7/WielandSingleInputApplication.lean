module

public import HigherToposTheory.Chapter7.WielandProjectionSupport
public import HigherToposTheory.Chapter7.WielandSingleInputCriterion
import HigherToposTheory.Chapter7.WielandSingleInputZero

/-!
# Testing the first comparison on one coordinate

In the unshifted one-generator case of HTT Warning 7.2.2.31, the only
remaining operation test is strictly above the positive generator degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

/-- Positive degrees of a discrete coordinate contribute no pointed classes. -/
theorem vanishing_above {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}
    (c : PMap x (zeroVertex (ZMod 2) n))
    (high : 0 < n → ∀ k, n < k → ∀ u, pointPullLinear c k u = 0) :
    ∀ k, n < k → ∀ u, pointPullLinear c k u = 0 := by
  intro k h u
  rcases Nat.eq_zero_or_pos n with h₀ | hp
  · have hs : Subsingleton (PointH (zeroVertex (ZMod 2) n) k) := by
      rw [h₀]
      exact zero_high k (by omega)
    rw [Subsingleton.elim u 0, map_zero]
  · exact high hp k h u

variable (M : UnstableModule)
local notation "d" => (fun i : Σ k, M.grade k => Sigma.fst i)

/-- One nonzero generator and detection of its class suffice in low degrees.
At degree zero the higher vanishing also holds without an extra assumption. -/
theorem projection_kernel (hy : (pointedSquares (gemPoint d)).Adem)
    (A : (freeCover M).Hom (shiftedModule (pointedSquares (gemPoint d)) 0 hy))
    (ha : ReadsPoint (gemPoint d) d 0 (𝟙 _) rfl A)
    {X : SSet.{0}} {x : X _⦋0⦌} (hx : (pointedSquares x).Adem) (p : PMap x (gemPoint d))
    (hk : ∀ k a, (shiftedPullback p 0 hx hy).map k (A.map k a) = 0 ↔
      (coverMap M).map k a = 0)
    (i : Σ k, M.grade k) (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, M.grade k, j.2 ≠ 0 → j = i)
    {Z : SSet.{0}} {z : Z _⦋0⦌} (b : PMap z x)
    (c : PMap x (zeroVertex (ZMod 2) i.1)) (hc : c.map = p.map ≫ gemProjection d i)
    (hd : pointPullLinear b i.1 (pointPullLinear c i.1 (fundamental i.1)) ≠ 0)
    (high : 0 < i.1 → ∀ k, i.1 < k → ∀ u, pointPullLinear c k u = 0) :
    ∀ k, LinearMap.ker (pointPullLinear (b.comp p (by simp)) k) =
      LinearMap.ker (pointPullLinear p k) := by
  have he : c = p.comp (RelativeMorphism.ofSimplex₀ (gemProjection d i)
      (gemPoint d) _ rfl) (by simp; rfl) := RelativeMorphism.ext hc
  refine kernel_of_single p b c ?_ hd ?_
  · rw [he]
    exact projection_single M hy A ha hx p hk i hi hu
  · exact vanishing_above c high

end HigherToposTheory.WielandTower.SingleInput
