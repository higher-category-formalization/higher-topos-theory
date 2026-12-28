module

import HigherToposTheory.Chapter7.WielandCyclicLoops

/-!
# Pointed loop classes for products of cocycle complexes
-/

open SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

-- Both degrees 0 and 1 become zero after the shift.
example (z : PClass b2 (loopPoint (gemPoint (fun i : Fin 2 => i.val)))) :
    z = RelativeMorphism.const.homotopyClass := by
  obtain ⟨a, rfl⟩ := cyclicLoopClass_surjective _ z
  refine Eq.trans ?_ (cyclicLoopClass_zero _)
  apply congrArg (cyclicLoopClass _)
  funext i
  exact Subtype.ext ((a i).property (Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ i.isLt)))

-- One factor in each degree. Only the tail needs coefficients.
example (z : PClass b2 (loopPoint (gemPoint (fun n : ℕ => n)))) :
    ∃ a : ℕ → ZMod 2, cyclicLoopClass (fun n : ℕ => n)
      (fun
        | 0 | 1 => ⟨0, fun _ => rfl⟩
        | k + 2 => ⟨a k, fun h => (Nat.succ_ne_zero k h).elim⟩) = z := by
  obtain ⟨b, rfl⟩ := cyclicLoopClass_surjective _ z
  refine ⟨fun k => (b (k + 2)).val, ?_⟩
  apply congrArg (cyclicLoopClass _)
  funext n
  match n with
  | 0 => exact Subtype.ext ((b 0).property rfl).symm
  | 1 => exact Subtype.ext ((b 1).property rfl).symm
  | _ + 2 => rfl

-- Above degree 1 every class has a representative with unrestricted coefficients.
example {ι : Type} (d : ι → ℕ) (hd : ∀ i, 2 ≤ d i)
    (z : PClass b2 (loopPoint (gemPoint d))) :
    ∃ a : ι → ZMod 2, cyclicLoopClass d
      (fun i => ⟨a i, fun h => (Nat.ne_of_gt (Nat.sub_pos_of_lt (hd i)) h).elim⟩) = z := by
  obtain ⟨b, hb⟩ := cyclicLoopClass_surjective d z
  exact ⟨fun i => (b i).val, hb⟩

end HigherToposTheory.WielandTower
