module

public import HigherToposTheory.Chapter7.WielandForgetPoint
public import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Steenrod squares on pointed cocycle classes

Postcomposition preserves the zero vertex. Forgetting the basepoint therefore
intertwines this operation with the ordinary cohomology square.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

variable {X : SSet.{0}} (x : X _⦋0⦌)

/-- Postcompose a pointed cocycle class with the simplicial square. -/
def pointSq (i n : ℕ) : PointH x n → PointH x (n + i) :=
  pushClass (steenrodSq i n) (steenrodSq_point i n)

/-- Forgetting stationarity at the basepoint commutes with every square. -/
theorem forgetPoint_sq (i n : ℕ) (a : PointH x n) :
    forgetPoint x (n + i) (pointSq x i n a) =
      mod2CohomologySq X i n (forgetPoint x n a) := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  rw [pointSq, pushClass_mk, forgetPoint_mk, forgetPoint_mk]
  rfl

end HigherToposTheory.WielandTower
