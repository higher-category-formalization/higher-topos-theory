module

public import HigherToposTheory.Chapter7.WielandLoopUnitRead

/-!
# The loop unit on pointed cyclic classes

The inverse cyclic class equivalence takes the homotopy class of the inverse
map representative. Thus the map computation also handles the two degrees
where the shifted coefficient is forced to vanish.
-/

public section

open SSet

namespace HigherToposTheory.WielandTower

/-- The loop unit realizes the shifted tuple used by the tower criterion. -/
theorem push_loopUnit {ι : Type} (d : ι → ℕ) (a : PositiveTuple (fun i => d i - 1)) :
    pushClass (loopUnit d) (loopUnit_point d) ((cyclicClassEquiv _).symm a) =
      cyclicLoopClass d a := by
  change pushClass (loopUnit d) (loopUnit_point d) ((cyclicMapEquiv _).symm a).homotopyClass = _
  rw [pushClass_mk]
  apply congrArg RelativeMorphism.homotopyClass
  exact RelativeMorphism.ext (loopUnit_cyclicMap d a)

end HigherToposTheory.WielandTower
