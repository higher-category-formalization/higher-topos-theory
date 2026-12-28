module

public import HigherToposTheory.Chapter7.WielandTranslationDefect
import HigherToposTheory.Chapter7.WielandDefectStrict
import HigherToposTheory.Chapter7.WielandShiftCoAction

/-! # Translation differences have zero defect -/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- In the translation identity for a difference, the value at the intermediate
cochain occurs twice and cancels modulo two. -/
theorem translationDefect_difference {n j : ℕ}
    (u : C n ⟶ C j) :
    translationDefect (coDifference u (fst _ _) (snd _ _)) = coZero j := by
  apply (strict_iff_defect_zero _).mp
  intro x c d
  let f := (ncEquiv _ j u).val
  let y := (shiftCo n).app _ (x, c)
  change f ((shiftCo n).app _ (x, (cycleSum n).app _ (c, d))) + f x =
    (f y + f x) + (f ((shiftCo n).app _ (y, d)) + f y)
  rw [add_comm (f y + f x), add_assoc, CharTwo.add_cancel_left]
  exact congrArg (fun z => f z + f x) (shiftCo_assoc _ x c d).symm

end HigherToposTheory.WielandTower
