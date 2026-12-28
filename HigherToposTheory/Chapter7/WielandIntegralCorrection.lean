module

public import HigherToposTheory.Chapter7.WielandTranslationCorrection
import HigherToposTheory.Chapter7.WielandDifferenceBoundary

/-! # Correcting a primitive by the coboundary of a translation integral -/

public section

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- If the second primitive is the translation difference of a cochain, its
integral's coboundary gives a pointed correction to the first primitive. -/
theorem correction_of_integral {n j : ℕ} (u : C n ⟶ C (j+1)) (v : C n ⊗ EM n ⟶ C j)
    (hv : v ≫ D j ≫ (cocycles (ZMod 2) (j+1)).ι = coDifference u (fst _ _) (snd _ _))
    (p : C n ⟶ C j) (hp : coDifference p (fst _ _) (snd _ _) = v) :
    HasTranslationCorrection u := by
  refine ⟨p ≫ D j, coZero_comp_boundary p, ?_⟩
  rw [Category.assoc, difference_boundary, hp, hv]

end HigherToposTheory.WielandTower
