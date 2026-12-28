module

public import HigherToposTheory.Chapter7.WielandShiftCoAction
public import HigherToposTheory.Chapter7.WielandShiftCoordinatePair

/-!
# Degeneracies of translation coordinates

The section determines the first coordinate compatibly with degeneracies.
Injectivity of translation in the cocycle then determines the second coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial Opposite MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- Translation coordinates commute with pullback along simplex epimorphisms. -/
theorem shiftPair_map {n : ℕ} (s : DegeneracySection (D n))
    {a b : SimplexCategory} (θ : a ⟶ b) [Epi θ] (x : (C n).obj (op b)) :
    shiftPair s (op a) ((C n).map θ.op x) =
      (C n ⊗ EM n).map θ.op (shiftPair s (op b) x) := by
  have hfst : (shiftPair s (op a) ((C n).map θ.op x)).1 =
      (C n).map θ.op (shiftPair s (op b) x).1 := by
    rw [shiftPair_fst, shiftPair_fst, (D n).naturality_apply, s.compat]
  refine Prod.ext hfst ?_
  apply shiftCo_injective (op a) ((C n).map θ.op (shiftPair s (op b) x).1)
  change (shiftCo n).app (op a) (_, _) =
    (shiftCo n).app (op a) ((C n ⊗ EM n).map θ.op (shiftPair s (op b) x))
  rw [← hfst, (shiftCo n).naturality_apply, shiftPair_spec]
  exact shiftPair_spec s _ _

end HigherToposTheory.WielandTower
