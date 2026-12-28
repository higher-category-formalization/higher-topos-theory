module

public import HigherToposTheory.Chapter7.WielandShiftCoAction
public import HigherToposTheory.Chapter7.WielandShiftCoordinatePair

/-!
# Translation in the coordinates of a coboundary section

For the strict translation identity in the argument for HTT Warning 7.2.2.31,
translating a cochain leaves its chosen lift fixed and adds to its residual cocycle.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Translation acts by addition on the second coordinate of the chosen decomposition. -/
theorem shiftPair_shift {n : ℕ} (s : DegeneracySection (coboundaryToCocycles (ZMod 2) n))
    (i : SimplexCategoryᵒᵖ) (x : (C n).obj i) (c : (EM n).obj i) :
    shiftPair s i ((shiftCo n).app i (x, c)) =
      ((shiftPair s i x).1,
        (emAdd (fst _ _) (snd _ _) : EM n ⊗ EM n ⟶ EM n).app i ((shiftPair s i x).2, c)) := by
  have hfst : (shiftPair s i ((shiftCo n).app i (x, c))).1 = (shiftPair s i x).1 := by
    rw [shiftPair_fst, shiftCo_boundary, shiftPair_fst]
  refine Prod.ext hfst ?_
  apply shiftCo_injective i (shiftPair s i x).1
  refine Eq.trans ?_ (shiftCo_assoc i (shiftPair s i x).1 (shiftPair s i x).2 c)
  have h := shiftPair_spec s i ((shiftCo n).app i (x, c))
  rw [← @Prod.mk.eta _ _ (shiftPair s i ((shiftCo n).app i (x, c))), hfst] at h
  exact h.trans (congrArg (fun y => (shiftCo n).app i (y, c)) (shiftPair_spec s i x).symm)

end HigherToposTheory.WielandTower
