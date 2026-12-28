module

import HigherToposTheory.Chapter7.WielandDoubleFaithful
import HigherToposTheory.Chapter7.WielandDoubleSquare

/-!
# Distinguishing the two shifts on a degree-three generator

The generator survives on the double loop. Its first square has coefficient
one and its second square vanishes. Using the single shift instead would
interchange these two answers.
-/

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

private def unitThree : {z : ZMod 2 // 3 - 1 - 1 = 0 → z = 0} :=
  ⟨1, by decide⟩

example :
    let A := relativeSides (loopSides b2)
    let u := doubleLoopCoordinate 3 unitThree
    (¬ RelCylinder A u (emZero 3)) ∧
    RelCylinder A (u ≫ steenrodSq 1 3) (doubleLoopCoordinate 4 ⟨1, by decide⟩) ∧
    RelCylinder A (u ≫ steenrodSq 2 3) (emZero 5) := by
  intro A u
  refine ⟨doubleLoopCoordinate_three_not_null unitThree (by decide), ?_, ?_⟩
  · exact doubleLoopCoordinate_steenrodSq 1 3 unitThree ⟨1, by decide⟩ (by decide)
  · rw [← doubleLoopCoordinate_zero 5]
    exact doubleLoopCoordinate_steenrodSq 2 3 unitThree ⟨0, fun _ => rfl⟩ (by decide)

end HigherToposTheory.WielandTower
