module

public import HigherToposTheory.Chapter7.WielandPreBlock
public import HigherToposTheory.Chapter7.WielandSplitLift

/-!
# Evaluating the sum of lifted Cartan blocks

For the tensor extension argument related to HTT Warning 7.2.2.31, test the
sum in the square compatibility equation on a joined tuple.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Only the block indexed by the length of the low tuple contributes.
Positive high arity ensures that this index occurs in the sum. -/
public theorem testOp_splitSum_joinLevel {a b B c l : ℕ} (k : ℕ) (ha : 0 < a) (hd : a + b ≤ B)
    (T : OpSpan c l) (x : Level a (2 ^ (B + l + 1))) (y : Level b l) :
    testOp (a + b) (2 ^ (B + l + 1) + l)
      (∑ r : Fin (a + b), splitOp l r.val hd (preBlock (a + b) k r.val c l T))
      (joinLevel x y) = testOp b l (preBlock (a + b) k b c l T) y := by
  rw [map_sum, Finset.sum_apply, Fintype.sum_eq_single (⟨b, by omega⟩ : Fin (a + b))]
  · rw [testOp_splitOp, splitTest_joinLevel, dite_eq_left rfl]
  · intro r hr
    rw [testOp_splitOp, splitTest_joinLevel, dite_eq_right (fun e => hr (Fin.ext e.symm))]

end HigherToposTheory.WielandUnstableSquares
