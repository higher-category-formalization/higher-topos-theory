module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-!
# Coboundaries of translation obstructions

The cochain differential distributes over the sum of the four faces
that measure coherence of successive translations.
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Taking the obstruction to coherence commutes with the cochain differential. -/
theorem translationObstruction_boundary {n j : ℕ} (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) :
    translationObstruction (w ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι) =
      translationObstruction w ≫ coboundaryToCocycles (ZMod 2) j ≫
        (cocycles (ZMod 2) (j + 1)).ι := by
  simp only [translationObstruction, ← Category.assoc, coSum_coboundary, coSum_cocycles]

end HigherToposTheory.WielandTower
