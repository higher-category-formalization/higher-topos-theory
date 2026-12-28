module

public import HigherToposTheory.Chapter7.WielandCochainDifference
public import HigherToposTheory.Chapter7.WielandCochainSumBoundary

/-!
# Coboundaries of translation integrals

Taking the coboundary of an integral gives a pointed cocycle with the
required translation difference, even if the integral itself is unpointed.
-/

public section

open CategoryTheory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- Translation difference commutes with the cochain differential. -/
theorem difference_boundary (p : C n ⟶ C j) :
    coDifference (p ≫ coboundaryToCocycles (ZMod 2) j ≫ (cocycles (ZMod 2) (j + 1)).ι)
        (fst _ _) (snd _ _) =
      coDifference p (fst _ _) (snd _ _) ≫ coboundaryToCocycles (ZMod 2) j ≫
        (cocycles (ZMod 2) (j + 1)).ι := by
  simp only [coDifference, ← Category.assoc, coSum_coboundary, coSum_cocycles]

/-- The coboundary is pointed because the target has just one vertex. -/
theorem coZero_comp_boundary (p : C n ⟶ C j) :
    coZero (X := C n) n ≫ p ≫ coboundaryToCocycles (ZMod 2) j = emZero (j + 1) := by
  change (emZero n ≫ (cocycles (ZMod 2) n).ι) ≫ _ = _
  rw [Category.assoc, emZero, SSet.const_comp, emZero]
  exact congrArg SSet.const (@Subsingleton.elim _
    (subsingleton_cocycles_obj (Nat.zero_lt_succ j)) _ _)

end HigherToposTheory.WielandTower
