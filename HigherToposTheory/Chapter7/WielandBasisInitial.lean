module

public import HigherToposTheory.Chapter7.WielandBasisBase
import Mathlib.Data.Fintype.Fin

/-! # Recovering the shuffle index from its horizontal positions -/

public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

variable {n : ℕ}

/-- The distinguished word for index `p` has exactly `p.val` horizontal steps. -/
theorem initial_card (p : Fin (n + 1)) : (initial p).card = p.val := by
  rw [initial, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ p.isLt)]

/-- Distinct shuffle indices give distinct sets of horizontal positions. -/
theorem initial_injective (n : ℕ) : Function.Injective (initial (n := n)) := by
  intro p q h
  apply Fin.ext
  rw [← initial_card p, h, initial_card]

end HigherToposTheory.WielandTower.ShuffleBasis
