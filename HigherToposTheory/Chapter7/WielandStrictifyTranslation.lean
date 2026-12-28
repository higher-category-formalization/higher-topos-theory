module

public import HigherToposTheory.Chapter7.WielandCoherentIntegral
public import HigherToposTheory.Chapter7.WielandDefectBoundary
public import HigherToposTheory.Chapter7.WielandDefectStrict
public import HigherToposTheory.Chapter7.WielandDefectSum

/-!
# Strictifying a translation primitive

Adding the coboundary of a translation integral cancels the defect over
ℤ/2 and preserves the original coboundary.
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- A coherent primitive of the defect gives a strictly additive representative
with the same coboundary. -/
theorem strictify_translation {n j : ℕ} (v : C n ⊗ EM n ⟶ C (j + 1))
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j)
    (hw : w ≫ D j ≫ (cocycles (ZMod 2) (j + 1)).ι = translationDefect v)
    (hc : CoherentTranslation w) :
    ∃ v₂ : C n ⊗ EM n ⟶ C (j + 1), StrictTranslation v₂ ∧
      v₂ ≫ D (j + 1) ≫ (cocycles (ZMod 2) (j + 2)).ι =
        v ≫ D (j + 1) ≫ (cocycles (ZMod 2) (j + 2)).ι := by
  obtain ⟨q, hq⟩ := coherent_translation_integral w hc
  refine ⟨coSum v (q ≫ D j ≫ (cocycles (ZMod 2) (j + 1)).ι), ?_, ?_⟩
  · rw [strict_iff_defect_zero, translationDefect_coSum, translationDefect_boundary,
      hq, hw, coSum_self]
  · rw [← Category.assoc, coSum_coboundary]
    simp only [Category.assoc, cocycles_ι_coboundary, comp_emZero, emAdd_emZero]

end HigherToposTheory.WielandTower
