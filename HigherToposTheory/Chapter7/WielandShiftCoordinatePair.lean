module

public import HigherToposTheory.Chapter7.WielandShiftFiber

/-!
# Coordinates in a coboundary fiber

For the strict translation argument in HTT Warning 7.2.2.31, the section
chooses an origin in each fiber. A cocycle translates that origin to the
given cochain.
-/

@[expose] public noncomputable section

open CategoryTheory SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

variable {n : ℕ} (s : DegeneracySection (D n)) (i : SimplexCategoryᵒᵖ) (x : (C n).obj i)

/-- Pair the section lift of the coboundary of `x` with the residual cocycle. -/
def shiftPair : (C n ⊗ EM n).obj i :=
  (s.lift i ((D n).app i x),
    (exists_shiftCo i (s.lift i ((D n).app i x)) x (s.right i _)).choose)

theorem shiftPair_fst : (shiftPair s i x).1 = s.lift i ((D n).app i x) :=
  rfl

theorem shiftPair_spec : (shiftCo n).app i (shiftPair s i x) = x :=
  (exists_shiftCo i (s.lift i ((D n).app i x)) x (s.right i _)).choose_spec

end HigherToposTheory.WielandTower
