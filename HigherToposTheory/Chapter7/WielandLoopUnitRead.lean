module

public import HigherToposTheory.Chapter7.WielandCyclicClasses
public import HigherToposTheory.Chapter7.WielandCyclicLoops
public import HigherToposTheory.Chapter7.WielandLoopUnitProduct

/-!
# The loop unit on cyclic representatives

For the tower comparison in HTT Warning 7.2.2.31, the loop unit realizes
the shifted coefficients before passage to pointed homotopy classes.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

variable {ι : Type}

/-- Applying the loop unit to a cyclic representative gives the chosen cyclic loop,
including the forced zero coefficients in degrees zero and one. -/
theorem loopUnit_cyclicMap (d : ι → ℕ) (a : PositiveTuple (fun i => d i - 1)) :
    ((cyclicMapEquiv _).symm a).map ≫ loopUnit d = (cyclicLoopMap d a).map := by
  apply loopOfCylinder_ext (gemPoint d)
  rw [cyclicLoopMap_eval, comp_whiskerRight]
  apply (gemHomEquiv d _).injective
  funext i
  change (_ ≫ _) ≫ gemProjection d i = gemLift d _ ≫ gemProjection d i
  rw [gemLift_projection, Category.assoc, Category.assoc, loopUnit_eval,
    ← comp_whiskerRight_assoc]
  exact loopUnitCoordinate_realize (d i) (a i)

end HigherToposTheory.WielandTower
