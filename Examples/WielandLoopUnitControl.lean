module

import HigherToposTheory.Chapter7.WielandLoopUnitEquiv

/-!
# Mixed degrees for the loop unit on pointed cyclic classes
-/

open SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

-- The unit in degree three survives alongside a zero in degree two and two forced zeros.
example :
    let d := fun i : Fin 4 => i.val
    let a : PositiveTuple (fun i => d i - 1) := fun i =>
      ⟨if i.val = 3 then 1 else 0, by
        intro h
        exact ite_eq_right (by dsimp [d] at h; omega)⟩
    pushClass (loopUnit d) (loopUnit_point d) ((cyclicClassEquiv _).symm a) ≠
      RelativeMorphism.const.homotopyClass := by
  intro d a h
  rw [← cyclicLoopClass_zero d, ← push_loopUnit] at h
  have he := (push_loopUnit_bijective d).injective h
  have e := congrArg (cyclicClassEquiv (fun i => d i - 1)) he
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at e
  exact one_ne_zero (α := ZMod 2) (congrArg Subtype.val (congrFun e 3))

-- Restricting to degrees zero and one leaves only the constant loop class.
example (a : PositiveTuple (fun i : Fin 2 => i.val - 1)) :
    pushClass (loopUnit Fin.val) (loopUnit_point Fin.val) ((cyclicClassEquiv _).symm a) =
      RelativeMorphism.const.homotopyClass := by
  rw [push_loopUnit, ← cyclicLoopClass_zero]
  apply congrArg (cyclicLoopClass _)
  funext i
  exact Subtype.ext ((a i).property (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ i.isLt)))

end HigherToposTheory.WielandTower
