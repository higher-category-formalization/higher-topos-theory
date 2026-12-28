module

public import HigherToposTheory.Chapter7.WielandObstructionBoundary
public import HigherToposTheory.Chapter7.WielandObstructionEvaluation

/-!
# Closedness of the obstruction to translation coherence
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- The coherence obstruction of any primitive of a translation defect is closed. -/
theorem translationObstruction_closed {n j : ℕ}
    (v : C n ⊗ EM n ⟶ C (j + 1)) (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j)
    (hw : w ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι =
      translationDefect v) :
    translationObstruction w ≫ coboundaryToCocycles (ZMod 2) j = emZero (j + 1) := by
  apply (cancel_mono (cocycles (ZMod 2) (j + 1)).ι).mp
  rw [Category.assoc, ← translationObstruction_boundary, hw]
  exact (coherent_iff_obstruction_zero _).mp (coherent_translationDefect v)

end HigherToposTheory.WielandTower
