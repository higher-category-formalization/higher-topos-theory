module

public import HigherToposTheory.Chapter7.WielandSquareProbeSphere
public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedEvaluate

/-!
# Spherical two-simplices are mod-two cycles

For the restriction of pointed cohomology in the Wieland test (HTT Warning
7.2.2.31), each of the three constant edges contributes zero separately.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoRank

open SimplicialEilenbergMacLane SquareProbe

variable {X : SSet.{0}} {x : X _⦋0⦌}

/-- A spherical two-simplex annihilates every degree-two coboundary. -/
theorem kills {s : X _⦋2⦌} (hs : Spherical x s) (c : X ⟶ cochains (ZMod 2) 1) :
    emEval (c ≫ coboundaryToCocycles (ZMod 2) 1) s = 0 := by
  rw [boundary_evaluation]
  apply Finset.sum_eq_zero
  intro i _
  apply normalized_evaluate c _ (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0)
  · intro h
    exact zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
  · change X.map _ (X.δ i s) = X.δ i s
    rw [hs i, ← NatTrans.naturality_apply]
    rfl

end HigherToposTheory.WielandTower.TwoRank
