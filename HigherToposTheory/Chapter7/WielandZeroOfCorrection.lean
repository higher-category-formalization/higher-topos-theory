module

public import HigherToposTheory.Chapter7.WielandTranslationCorrection
public import HigherToposTheory.Chapter7.WielandZeroPrimitive
import HigherToposTheory.Chapter7.WielandCochainSumBoundary
import HigherToposTheory.Chapter7.WielandDifferenceCancel
import HigherToposTheory.Chapter7.WielandInvariantPrimitive

/-! # Vanishing of a pointed operation by translation correction -/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Adding a cocycle correction preserves the coboundary and makes the universal
primitive invariant under translation, so it descends to a pointed primitive of `f`. -/
theorem UniversalPrimitive.zero_of_correction {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (hu : UniversalPrimitive f u)
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1))
    (hc : HasTranslationCorrection u) : pointRep _ f hf = 0 := by
  obtain ⟨g, hg, hd⟩ := hc
  apply (pointRep_zero_iff_primitive hf).mpr
  refine descend_invariant_primitive (coSum (g ≫ (cocycles (ZMod 2) k).ι) u) ?_ ?_
    ((difference_eq_iff_sum_invariant _ _).mp hd)
  · rw [comp_coSum, ← Category.assoc, hg, hu.zero]
    exact coZero_coSum _
  · rw [coSum_coboundary, Category.assoc, cocycles_ι_coboundary, comp_emZero,
      emZero_emAdd, hu.boundary]

end HigherToposTheory.WielandTower
