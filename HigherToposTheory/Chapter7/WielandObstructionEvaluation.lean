module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-!
# Detecting coherence by the translation obstruction

The four faces group into the two ways of composing three translations.
In characteristic two their sum vanishes exactly when the two values agree.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- Evaluate the four faces of the obstruction on three successive translations. -/
theorem nc_translationObstruction (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j)
    (x : (C n) _⦋j⦌) (c d e : (EM n) _⦋j⦌) :
    (ncEquiv _ j (translationObstruction w)).val (((x, c), d), e) =
      ((ncEquiv _ j w).val ((x, c), d) +
        (ncEquiv _ j w).val ((x, (cycleSum n).app _ (c, d)), e)) +
      ((ncEquiv _ j w).val (((shiftCo n).app _ (x, c), d), e) +
        (ncEquiv _ j w).val ((x, c), (cycleSum n).app _ (d, e))) := rfl

/-- A translation cochain is coherent exactly when its obstruction vanishes. -/
theorem coherent_iff_obstruction_zero (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) :
    CoherentTranslation w ↔ translationObstruction w = coZero j := by
  constructor
  · intro hw
    apply (ncEquiv _ j).injective
    apply Subtype.ext
    funext ⟨⟨⟨x, c⟩, d⟩, e⟩
    rw [nc_translationObstruction, nc_coZero_val (X := ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n) j
      (((x, c), d), e)]
    exact CharTwo.add_eq_zero.mpr (hw x c d e)
  · intro hw x c d e
    have h := nc_translationObstruction w x c d e
    rw [hw, nc_coZero_val (X := ((C n ⊗ EM n) ⊗ EM n) ⊗ EM n) j (((x, c), d), e)] at h
    exact CharTwo.add_eq_zero.mp h.symm

end HigherToposTheory.WielandTower
