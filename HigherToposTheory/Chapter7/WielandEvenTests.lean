module

public import HigherToposTheory.Chapter7.WielandEvenRange
import HigherToposTheory.Chapter7.WielandFirstAll
import HigherToposTheory.Chapter7.WielandOddFirst
import HigherToposTheory.Chapter7.WielandOddSum

/-!
# Reduction to even left indices

Applying the first square to an even-index relation raises its left index
by one. On the right, the coefficient change agrees with the first square
on each outer operation.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- A first-square action transports a positive even relation to its odd successor. -/
theorem ademAt_odd_of_even {M : SquareAction}
    (h : ∀ i n : ℕ, 0 < i → ∀ x : M.grade n, M.AdemAt 1 i n x)
    {a b n : ℕ} (hp : 0 < a) (ha : Even a) (hab : a < 2 * b) {x : M.grade n}
    (hx : M.AdemAt a b n x) : M.AdemAt (a + 1) b n x := by
  unfold SquareAction.AdemAt at hx ⊢
  rw [← first_even h hp ha, hx]
  exact first_adem_sum h ha hab x

/-- The odd successor of each positive even universal test follows from that test. -/
theorem universalAdem_odd_of_even {a b n : ℕ} (hp : 0 < a) (ha : Even a)
    (hab : a < 2 * b) (h : UniversalAdem a b n) : UniversalAdem (a + 1) b n := by
  rw [universalAdem_iff] at h ⊢
  exact fun X x ↦ ademAt_odd_of_even (ordinary_first_all X) hp ha hab (h X x)

/-- The remaining Adem relations are equivalent to just the even universal tests. -/
theorem remainingAdem_iff_even :
    RemainingAdem ↔ ∀ a b n : ℕ, 2 ≤ a → Even a → a < 2 * b → 2 ≤ b → b ≤ n →
      UniversalAdem a b n :=
  remainingAdem_iff_even_of_step fun _ _ _ hp ha hab _ _ ↦
    universalAdem_odd_of_even (by omega) ha (by omega)

end HigherToposTheory.WielandTower
