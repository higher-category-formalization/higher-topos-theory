module

public import HigherToposTheory.Chapter7.WielandTranslationCorrection
public import HigherToposTheory.Chapter7.WielandZeroPrimitive
import HigherToposTheory.Chapter7.WielandCochainSumBoundary
import HigherToposTheory.Chapter7.WielandDifferenceCancel

/-! # Translation corrections for zero pointed operations

Adding the pullback of a pointed primitive to the universal primitive
gives a cocycle. The pullback is unchanged by closed translations.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A zero pointed class supplies a correction for every universal primitive. -/
theorem UniversalPrimitive.correction_of_zero {n k : ℕ} {f : EM (n + 1) ⟶ EM (k + 1)}
    {u : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k} (hu : UniversalPrimitive f u)
    (hf : f.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1))
    (hz : pointRep _ f hf = 0) : HasTranslationCorrection u := by
  obtain ⟨a, ha, hb⟩ := (pointRep_zero_iff_primitive hf).mp hz
  let d := coboundaryToCocycles (ZMod 2) n
  obtain ⟨g, hg⟩ := exists_cycle_of_same_boundary (d ≫ a) u (by
    rw [Category.assoc, hb, hu.boundary])
  refine ⟨g, ?_, (difference_eq_iff_sum_invariant _ _).mpr ?_⟩
  · apply (cancel_mono (cocycles (ZMod 2) k).ι).mp
    have h := congrArg (d ≫ ·) ha
    rw [← Category.assoc, comp_emZero] at h
    rw [Category.assoc, hg, comp_coSum, hu.zero, coSum_coZero, ← Category.assoc,
      show coZero (X := cochains (ZMod 2) n) n ≫ d = emZero (n + 1) from
        coZero_comp_coboundary n, h]
    rfl
  · have hsum : coSum (coSum (d ≫ a) u) u = d ≫ a := by
      calc
        _ = coSum (d ≫ a) (coSum u u) := by
          ext i x
          apply Subtype.ext
          exact add_assoc _ _ _
        _ = _ := by rw [coSum_self, coSum_coZero]
    intro T x c
    rw [hg, hsum, ← Category.assoc]
    unfold d
    rw [coSum_coboundary, Category.assoc, cocycles_ι_coboundary, comp_emZero,
      emAdd_emZero, Category.assoc]

end HigherToposTheory.WielandTower
