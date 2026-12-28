module

public import HigherToposTheory.Chapter7.WielandSingleGEMSection
import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# Binary splitting for a singleton Wieland product

In the finite product test for HTT Warning 7.2.2.31, every pointed class
already comes from the chosen factor when the index type is a singleton.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM SeedKernel SeedCup GEMBasis StartTower JointTower SimplicialEilenbergMacLane

variable {ι : Type} [Subsingleton ι] (e : ι → ℕ) (i : ι)

/-- Pullback along the unique projection is surjective in every degree. -/
theorem proj_surjective (k : ℕ) : Function.Surjective (pointPullLinear (proj e i) k) := by
  obtain ⟨s, hs⟩ := proj_retract e i
  refine pointPullLinear_surjective_of_comp s (proj e i) ?_ k
  intro n a
  refine ⟨a, ?_⟩
  have h : (proj e i).comp s (by simp) =
      (RelativeMorphism.ofSimplex₀ (𝟙 _) (gemPoint e) (gemPoint e) rfl : PMap _ _) :=
    RelativeMorphism.ext hs
  rw [h]
  exact Quot.inductionOn a fun _ ↦ rfl

/-- A singleton product satisfies the binary test without any unary generation hypothesis. -/
theorem binary_single : Binary e i := by
  intro k a
  exact Hull.seed (Or.inl (proj_surjective e i k a))

end HigherToposTheory.WielandTower.SingleGEM
