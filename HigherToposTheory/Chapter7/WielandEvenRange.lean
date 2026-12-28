module

public import HigherToposTheory.Chapter7.WielandFirstUniversal

/-!
# Even left indices in the universal Adem tests

If each even relation implies its odd successor whenever both are in range,
only the even tests remain.
-/

public section

namespace HigherToposTheory.WielandTower

/-- Reduce the remaining universal tests to even left indices by passing
from each even index to its successor when both lie below twice the right index. -/
theorem remainingAdem_iff_even_of_step
    (step : ∀ a b n : ℕ, 2 ≤ a → Even a → a + 1 < 2 * b → 2 ≤ b → b ≤ n →
      UniversalAdem a b n → UniversalAdem (a + 1) b n) :
    RemainingAdem ↔ ∀ a b n : ℕ, 2 ≤ a → Even a → a < 2 * b → 2 ≤ b → b ≤ n →
      UniversalAdem a b n := by
  rw [remainingAdem_iff_two_le]
  constructor
  · exact fun h a b n ha _ => h a b n ha
  · intro h a b n ha hab hb hn
    obtain he | ⟨k, rfl⟩ := Nat.even_or_odd a
    · exact h a b n ha he hab hb hn
    have hk : 2 ≤ 2 * k := by omega
    exact step (2 * k) b n hk (even_two_mul k) hab hb hn
      (h (2 * k) b n hk (even_two_mul k) (by omega) hb hn)

end HigherToposTheory.WielandTower
