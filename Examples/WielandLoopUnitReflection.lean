module

import HigherToposTheory.Chapter7.WielandClassCalculus
import HigherToposTheory.Chapter7.WielandGeneratorIndex
import HigherToposTheory.Chapter7.WielandLoopClassFaithful
import HigherToposTheory.Chapter7.WielandLoopUnitFaithful

/-!
# Cyclic classes under the looped unit
-/

open SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

-- Only degree three survives both shifts, so extending the unit by zero gives one generator.
example :
    let d : Fin 4 → ℕ := Fin.val
    let a := (positiveTupleEquiv (fun i => d i - 1 - 1)).symm (fun _ => 1)
    pushClass (loopMap (loopUnit d) _ _ (loopUnit_point d)) (loopMap_point _ _ _ _)
      (cyclicLoopClass (fun i => d i - 1) a) ≠ RelativeMorphism.const.homotopyClass := by
  intro d a h
  have hz := pushClass_const (x := b2) (loopMap (loopUnit d) _ _ (loopUnit_point d))
    (loopMap_point _ _ _ _)
  have he := pushLoop_loopUnit_injective d (h.trans hz.symm)
  have ht := cyclicLoopClass_injective (fun i => d i - 1)
    (he.trans (cyclicLoopClass_zero (fun i => d i - 1)).symm)
  have h3 : (a 3).val = 1 :=
    positiveTupleEquiv_symm_apply (fun i => d i - 1 - 1) (fun _ => 1) 3 Nat.zero_lt_one
  exact one_ne_zero (h3.symm.trans (congrArg Subtype.val (congrFun ht 3)))

-- At degree two even the last factor has only the pointed zero coefficient.
example (z : PClass b2 (loopPoint (gemPoint (fun i : Fin 3 => i.val - 1)))) :
    pushClass (loopMap (loopUnit (Fin.val : Fin 3 → ℕ)) _ _ (loopUnit_point _))
      (loopMap_point _ _ _ _) z = RelativeMorphism.const.homotopyClass := by
  obtain ⟨a, rfl⟩ := cyclicLoopClass_surjective _ z
  have ha : a = fun _ => ⟨0, fun _ => rfl⟩ := by
    funext i
    exact Subtype.ext ((a i).property (by change i.val - 1 - 1 = 0; omega))
  rw [ha, cyclicLoopClass_zero, pushClass_const]

end HigherToposTheory.WielandTower
