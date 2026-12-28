module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Free operation values on double loops

For HTT Warning 7.2.2.31, increasing the shift by one lets the existing
loop evaluation read double loops. Keeping both predecessors explicit
matches the degrees of the two successive loop coordinates.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- Pointed coefficients after looping the shifted product twice. -/
abbrev DoubleTuple := PositiveTuple (fun i => d i - t - 1 - 1)

/-- Read a double loop as a loop at the next shift. -/
def doubleShift (a : DoubleTuple d t) : LoopTuple d (t + 1) :=
  fun i => ⟨(a i).val, fun h => (a i).property (by simpa only [← Nat.sub_sub] using h)⟩

theorem doubleShift_val (a : DoubleTuple d t) (i : ι) :
    (doubleShift d t a i).val = (a i).val := rfl

/-- Evaluate on double loops, retaining the pointedness condition in truncated degrees. -/
def doubleValue (v : (freeOn d).grade k) (a : DoubleTuple d t) :
    {z : ZMod 2 // k - t - 1 - 1 = 0 → z = 0} :=
  let b := loopValue d (t + 1) k v (doubleShift d t a)
  ⟨b.val, fun h => b.property (by simpa only [← Nat.sub_sub] using h)⟩

theorem doubleValue_val (v : (freeOn d).grade k) (a : DoubleTuple d t) :
    (doubleValue d t k v a).val = (loopValue d (t + 1) k v (doubleShift d t a)).val := rfl

end HigherToposTheory.WielandTower
