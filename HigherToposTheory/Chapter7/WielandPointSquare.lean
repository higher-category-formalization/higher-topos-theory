module

public import HigherToposTheory.Chapter7.WielandPointAddition
public import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandFirstAdem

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

/-- The double first square vanishes by a contraction fixed at the basepoint. -/
theorem pointSq_sqOne (n : ℕ) (a : PointH x n) :
    pointSq x 1 (n + 1) (pointSq x 1 n a) = pointZero x (n + 2) := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  rw [pointSq, pointSq, pushClass_mk, pushClass_mk, pointZero]
  apply Quot.sound
  apply (RelCylinder.iff_homotopy _ _).mp
  change RelCylinder (.ofSimplex x) ((f.map ≫ steenrodSq 1 n) ≫ steenrodSq 1 (n + 1))
    (emZero (n + 2))
  rw [Category.assoc]
  exact sqOne_sqOne_relative _ f.map f.comm

end HigherToposTheory.WielandTower
