module

public import HigherToposTheory.Chapter7.WielandShiftComposite

/-!
# Adem relations for shifted square actions

For the Sullivan argument in HTT Warning 7.2.2.31, shifting the target of a
free extension preserves the Adem relations, including in the zero grades
below the shift.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

-- After evaluation the common output degree is (n + b + a) - t.
private theorem adem_composite (M : SquareAction) (h : M.Adem) (a b : ℕ) (hab : a < 2 * b)
    (n d : ℕ) (hd : n + b + a = d) (x : M.grade n) :
    M.composite a b n d hd x =
      ∑ j : Fin (a / 2 + 1),
        ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
          M.composite (a + b - j.val) j.val n d (by omega) x := by
  subst d
  exact h a b hab n x

/-- Shifting an action up by any number of degrees preserves the Adem relations. -/
theorem shiftedAction_adem (M : SquareAction) (t : ℕ) (h : M.Adem) :
    (shiftedAction M t).Adem := by
  intro a b hab n x
  change (shiftedAction M t).composite a b n (n + b + a) rfl x = _
  rcases lt_or_ge n t with hn | hn
  · simp only [shiftedAction_composite_low M t _ _ _ _ _ x hn, smul_zero, Finset.sum_const_zero]
  · have hd : t ≤ n + b + a := by omega
    have inj : Function.Injective (shiftedEval M t (n + b + a) hd) := by
      intro u v huv
      funext
      exact huv
    apply inj
    simp only [map_sum, map_smul, shiftedAction_composite M t _ _ _ _ _ x hn hd]
    exact adem_composite M h a b hab (n - t) (n + b + a - t) (by omega) (x hn)

/-- The shifted unstable module used as a target for free extensions. -/
def shiftedModule (M : SquareAction) (t : ℕ) (h : M.Adem) : UnstableModule :=
  ⟨shiftedAction M t, shiftedAction_adem M t h⟩

end HigherToposTheory.WielandTower
