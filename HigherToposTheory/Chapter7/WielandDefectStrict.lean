module

public import HigherToposTheory.Chapter7.WielandDefectEvaluation

/-!
# Detecting strict translation by the defect

For HTT Warning 7.2.2.31, strictness equates the sum of the two successive
translation values with the value on the composite.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- A translation cochain is strict exactly when its defect vanishes. -/
theorem strict_iff_defect_zero {n j : ℕ} (v : C n ⊗ EM n ⟶ C j) :
    StrictTranslation v ↔ translationDefect v = coZero j := by
  constructor
  · intro hv
    apply (ncEquiv _ j).injective
    apply Subtype.ext
    funext ⟨⟨x, c⟩, d⟩
    rw [nc_translationDefect, nc_coZero_val (X := (C n ⊗ EM n) ⊗ EM n) j ((x, c), d)]
    exact CharTwo.add_eq_zero.mpr (hv x c d).symm
  · intro hv x c d
    have h := nc_translationDefect v x c d
    rw [hv, nc_coZero_val (X := (C n ⊗ EM n) ⊗ EM n) j ((x, c), d)] at h
    exact (CharTwo.add_eq_zero.mp h.symm).symm

end HigherToposTheory.WielandTower
