module

public import HigherToposTheory.Chapter7.WielandStrictTranslation
import HigherToposTheory.Chapter7.WielandCoboundarySurjective
import HigherToposTheory.Chapter7.WielandDegeneracySection
import HigherToposTheory.Chapter7.WielandShiftIntegration
import HigherToposTheory.Chapter7.WielandShiftEvaluation

/-! # Integrating a strict translation cocycle -/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- A strict translation cocycle is the difference of a normalized cochain.
A section of the coboundary compatible with degeneracies supplies a basepoint
in each fiber for the integration. -/
theorem strict_translation_integral {n j : ℕ} (v : C n ⊗ EM n ⟶ C j)
    (hv : StrictTranslation v) :
    ∃ p : C n ⟶ C j, coDifference p (fst _ _) (snd _ _) = v := by
  obtain ⟨s⟩ := exists_degeneracy_section (coboundaryToCocycles (ZMod 2) n)
    (coboundary_surjective n)
  obtain ⟨p, hp⟩ := exists_shift_integral s v
  exact ⟨p, shift_integral_difference s v hv p hp⟩

end HigherToposTheory.WielandTower
