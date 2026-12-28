module

public import HigherToposTheory.Chapter7.WielandTranslationDefect

/-!
# Coboundaries of translation defects

The differential commutes with the sum over the two successive translations
and their composite.
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Taking the translation defect commutes with the cochain differential. -/
theorem translationDefect_boundary {n j : ℕ} (v : C n ⊗ EM n ⟶ C j) :
    translationDefect (v ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι) =
      translationDefect v ≫ coboundaryToCocycles (ZMod 2) j ≫
        (cocycles (ZMod 2) (j + 1)).ι := by
  simp only [translationDefect, ← Category.assoc, coSum_coboundary, coSum_cocycles]

end HigherToposTheory.WielandTower
