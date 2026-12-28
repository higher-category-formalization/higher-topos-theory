module

public import HigherToposTheory.Chapter7.WielandDefectEvaluation
public import HigherToposTheory.Chapter7.WielandShiftPairCompose

/-!
# Evaluating the defect of a translation integral

For HTT Warning 7.2.2.31, apply coherence to the translation from the section
lift to the original cochain followed by the two given translations.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Integrating a coherent pair of translations from a section recovers the
original cochain as the translation defect of the integral. -/
theorem pair_integral_defect {n j : ℕ}
    (s : DegeneracySection (coboundaryToCocycles (ZMod 2) n))
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) (hw : CoherentTranslation w)
    (q : C n ⊗ EM n ⟶ C j)
    (hq : ∀ (x : (C n) _⦋j⦌) (c : (EM n) _⦋j⦌),
      (ncEquiv _ j q).val (x, c) = (ncEquiv _ j w).val (shiftPair s _ x, c)) :
    translationDefect q = w := by
  apply (ncEquiv _ j).injective
  apply Subtype.ext
  funext ⟨⟨x, c⟩, d⟩
  rw [nc_translationDefect, hq, hq, hq, shiftPair_shift]
  have h := hw (shiftPair s _ x).1 (shiftPair s _ x).2 c d
  erw [h, CharTwo.add_cancel_right]
  change (ncEquiv _ j w).val (((shiftCo n).app _ (shiftPair s _ x), c), d) = _
  rw [shiftPair_spec]

end HigherToposTheory.WielandTower
