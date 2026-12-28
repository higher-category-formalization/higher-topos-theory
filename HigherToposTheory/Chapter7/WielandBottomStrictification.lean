module

public import HigherToposTheory.Chapter7.WielandBottomCoherence
public import HigherToposTheory.Chapter7.WielandDefectAxes
public import HigherToposTheory.Chapter7.WielandReduceTranslation
public import HigherToposTheory.Chapter7.WielandStrictifyTranslation

/-!
# Strictification in the bottom positive degree

A primitive of the translation defect can be reduced without changing its
coboundary. In the bottom positive degree the reduced primitive is coherent.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- A primitive of the defect suffices to strictify a translation vanishing
at zero when the primitive has the same positive degree as the input. -/
theorem strictify_bottom_translation {n : ℕ}
    (hn : 0 < n) (v : C n ⊗ EM n ⟶ C (n + 1))
    (hv : lift (𝟙 (C n)) (emZero n) ≫ v = coZero (n + 1))
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C n)
    (hw : w ≫ D n ≫ (cocycles (ZMod 2) (n + 1)).ι = translationDefect v) :
    ∃ v₂ : C n ⊗ EM n ⟶ C (n + 1), StrictTranslation v₂ ∧
      v₂ ≫ D (n + 1) ≫ (cocycles (ZMod 2) (n + 2)).ι =
        v ≫ D (n + 1) ≫ (cocycles (ZMod 2) (n + 2)).ι := by
  obtain ⟨w₂, hr, he⟩ := exists_reduced_translation w (hw.symm ▸ reduced_translationDefect v hv)
  have hw₂ := he.trans hw
  exact strictify_translation v w₂ hw₂ (coherent_of_reduced_primitive hn v w₂ hw₂ hr)

end HigherToposTheory.WielandTower
