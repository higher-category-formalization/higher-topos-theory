module

public import HigherToposTheory.Chapter7.WielandEvenTests
import HigherToposTheory.Chapter7.WielandFirstAll
import HigherToposTheory.Chapter7.WielandAdemRange

/-!
# Reduction to powers of two in the universal Adem tests

The nonpower step can use smaller left indices at arbitrary input degrees.
We therefore induct on ordinary classes before returning to universal tests.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Given the smaller-index step for positive nonpowers, it suffices to test
the universal classes at left indices 2, 4, 8, and so on. -/
theorem remainingAdem_iff_powers_of_step
    (step : ∀ (M : SquareAction) (a : ℕ),
      (∀ i j : ℕ, i < a → i < 2 * j → ∀ n, ∀ x : M.grade n, M.AdemAt i j n x) →
      0 < a → (¬ ∃ k : ℕ, a = 2 ^ k) →
      ∀ b, a < 2 * b → ∀ n, ∀ x : M.grade n, M.AdemAt a b n x) :
    RemainingAdem ↔ ∀ k b n : ℕ, 1 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n →
      UniversalAdem (2 ^ k) b n := by
  constructor
  · exact fun h k b n _ => h (2 ^ k) b n (Nat.pow_pos (by decide))
  intro powers
  have ordinary (X : SSet.{0}) (a : ℕ) :
      ∀ b, a < 2 * b → ∀ n, ∀ x : (ordinarySquares X).grade n,
        (ordinarySquares X).AdemAt a b n x := by
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      by_cases ha : a = 0
      · subst a
        exact fun b _ => SquareAction.ademAt_zero _ b
      by_cases hp : ∃ k : ℕ, a = 2 ^ k
      · obtain ⟨k, rfl⟩ := hp
        intro b hab n x
        cases k with
        | zero => exact ordinary_first_all X b n (by omega) x
        | succ k =>
          rcases le_or_gt b n with hn | hn
          · have h := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
            exact (universalAdem_iff _ _ _).mp
              (powers (k + 1) b n (by omega) hab (by omega) hn) X x
          · exact SquareAction.ademAt_of_lt hn x
      exact step _ a (fun i j hi => ih i hi j) (Nat.pos_of_ne_zero ha) hp
  apply remainingAdem_iff_even.mpr
  intro a b n _ _ hab _ _
  exact (universalAdem_iff a b n).mpr fun X => ordinary X a b hab n

end HigherToposTheory.WielandTower
