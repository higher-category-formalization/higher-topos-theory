module

public import HigherToposTheory.Chapter7.WielandShiftAction

/-!
# Composites of shifted squares

For the Sullivan tower in HTT Warning 7.2.2.31, evaluating a shifted Adem
relation requires a common output degree for all its summands. Below the
shift, the first square vanishes even if its target reaches the shift.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

private theorem composite_transport (M : SquareAction) (a b n k d : ℕ)
    (hk : n + b = k) (hd : k + a = d) (x : M.grade n) :
    Eq.rec (motive := fun m _ => M.grade m)
      (M.sq a k (Eq.rec (motive := fun m _ => M.grade m) (M.sq b n x) hk)) hd =
        M.composite a b n d (by omega) x := by
  subst k d
  rfl

/-- Evaluation commutes with a pair of squares transported to a common degree. -/
theorem shiftedAction_composite (M : SquareAction) (t a b n d : ℕ) (h : n + b + a = d)
    (x : (shiftedAction M t).grade n) (hn : t ≤ n) (hd : t ≤ d) :
    shiftedEval M t d hd ((shiftedAction M t).composite a b n d h x) =
      M.composite a b (n - t) (d - t) (by omega) (x hn) := by
  subst d
  have hk : t ≤ n + b := by omega
  change ((shiftedAction M t).sq a (n + b) ((shiftedAction M t).sq b n x)) hd = _
  rw [shiftedAction_sq M t a _ _ hk hd, shiftedAction_sq M t b _ x hn hk]
  exact composite_transport M a b (n - t) (n + b - t) (n + b + a - t)
    (by omega) (by omega) (x hn)

/-- A composite starting below the shift is zero in every output degree. -/
theorem shiftedAction_composite_low (M : SquareAction) (t a b n d : ℕ) (h : n + b + a = d)
    (x : (shiftedAction M t).grade n) (hn : n < t) :
    (shiftedAction M t).composite a b n d h x = 0 := by
  subst d
  simp only [SquareAction.composite, shiftedAction_sq_low M t b n x hn, map_zero]

end HigherToposTheory.WielandTower
