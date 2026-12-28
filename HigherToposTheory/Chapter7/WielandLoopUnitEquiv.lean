module

public import HigherToposTheory.Chapter7.WielandLoopClassFaithful
public import HigherToposTheory.Chapter7.WielandLoopUnitClass

/-!
# The loop unit on classes from the pointed cyclic nerve

For the shifted product comparison in HTT Warning 7.2.2.31, the loop unit
preserves and detects the full tuple, including the forced zeros in degrees
zero and one.
-/

public section

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- The loop unit induces a bijection on pointed classes from the cyclic nerve. -/
theorem push_loopUnit_bijective {ι : Type} (d : ι → ℕ) :
    Function.Bijective (pushClass (x := b2) (loopUnit d) (loopUnit_point d)) := by
  have e : pushClass (x := b2) (loopUnit d) (loopUnit_point d) =
      cyclicLoopClass d ∘ cyclicClassEquiv (fun i => d i - 1) := by
    funext x
    rw [Function.comp_apply, ← push_loopUnit, Equiv.symm_apply_apply]
  rw [e]
  exact Function.Bijective.comp ⟨cyclicLoopClass_injective d, cyclicLoopClass_surjective d⟩
    (cyclicClassEquiv _).bijective

end HigherToposTheory.WielandTower
