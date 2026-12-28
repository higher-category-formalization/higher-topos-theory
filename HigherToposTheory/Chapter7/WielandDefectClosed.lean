module

public import HigherToposTheory.Chapter7.WielandDefectBoundary
public import HigherToposTheory.Chapter7.WielandDefectDifference

/-!
# Closedness of the translation defect
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- If a cochain bounds the translation difference of `u`, its translation defect is closed. -/
theorem translationDefect_closed {n j : ℕ} (u : C n ⟶ C (j + 1)) (v : C n ⊗ EM n ⟶ C j)
    (hv : v ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι =
      coDifference u (fst _ _) (snd _ _)) :
    translationDefect v ≫ coboundaryToCocycles (ZMod 2) j = emZero (j + 1) := by
  apply (cancel_mono (cocycles (ZMod 2) (j + 1)).ι).mp
  rw [Category.assoc, ← translationDefect_boundary, hv]
  exact translationDefect_difference u

end HigherToposTheory.WielandTower
