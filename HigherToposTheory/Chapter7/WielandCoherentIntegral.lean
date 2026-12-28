module

public import HigherToposTheory.Chapter7.WielandTranslationDefect
import HigherToposTheory.Chapter7.WielandCoboundarySurjective
import HigherToposTheory.Chapter7.WielandDegeneracySection
import HigherToposTheory.Chapter7.WielandPairIntegration
import HigherToposTheory.Chapter7.WielandPairEvaluation

/-! # Integrating a coherent translation cocycle -/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Every coherent translation cocycle is the defect of a normalized cochain.
A section compatible with degeneracies chooses the base simplex in each fiber. -/
theorem coherent_translation_integral {n j : ℕ}
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) (hw : CoherentTranslation w) :
    ∃ q : C n ⊗ EM n ⟶ C j, translationDefect q = w := by
  obtain ⟨s⟩ := exists_degeneracy_section (coboundaryToCocycles (ZMod 2) n)
    (coboundary_surjective n)
  obtain ⟨q, hq⟩ := exists_pair_integral s w
  exact ⟨q, pair_integral_defect s w hw q hq⟩

end HigherToposTheory.WielandTower
