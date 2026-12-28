module

public import HigherToposTheory.Chapter7.WielandShiftPairCompose

/-!
# Evaluating the difference of a translation integral

For HTT Warning 7.2.2.31, compute both values from the same section lift.
The strict identity splits the translated value into two summands, and the
contribution from the lift to the original cochain cancels modulo two.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

variable {n j : ℕ}

/-- The difference of the cochain obtained by evaluating a strict translation cocycle
from the chosen section recovers the cocycle. -/
theorem shift_integral_difference
    (s : DegeneracySection (coboundaryToCocycles (ZMod 2) n))
    (v : C n ⊗ EM n ⟶ C j) (hv : StrictTranslation v) (p : C n ⟶ C j)
    (hp : ∀ x : (C n) _⦋j⦌, (ncEquiv _ j p).val x = (ncEquiv _ j v).val (shiftPair s _ x)) :
    coDifference p (fst _ _) (snd _ _) = v := by
  apply (ncEquiv _ j).injective
  apply Subtype.ext
  funext ⟨x, c⟩
  change (ncEquiv _ j p).val ((shiftCo n).app _ (x, c)) + (ncEquiv _ j p).val x =
    (ncEquiv _ j v).val (x, c)
  rw [hp, hp, shiftPair_shift, hv, add_comm (_ + _)]
  erw [CharTwo.add_cancel_left]
  change (ncEquiv _ j v).val ((shiftCo n).app _ (shiftPair s _ x), c) = _
  rw [shiftPair_spec]

end HigherToposTheory.WielandTower
