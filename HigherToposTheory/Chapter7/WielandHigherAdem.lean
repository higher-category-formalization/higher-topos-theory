module

public import HigherToposTheory.Chapter7.WielandPointAdem
import HigherToposTheory.Chapter7.WielandAdemRange

/-!
# Higher universal Adem tests

For the pointed square action in the approach to HTT Warning 7.2.2.31,
the first-index family leaves only tests with both indices at least two.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Given the first-index relations, the remaining tests can be restricted
to left indices at least two. -/
theorem remainingAdem_iff_higher
    (hone : ∀ b n : ℕ, 0 < b → b ≤ n → UniversalAdem 1 b n) :
    RemainingAdem ↔ ∀ a b n : ℕ, 2 ≤ a → a < 2 * b → 2 ≤ b → b ≤ n → UniversalAdem a b n := by
  rw [remainingAdem_iff_pointed]
  constructor
  · intro h a b n _ hab _ _
    exact (universalAdem_iff_pointed a b n).2 fun X x v => h X x a b hab n v
  · intro h X x
    rw [SquareAction.adem_iff_forall]
    intro a b hab n v
    by_cases hn : n < b
    · exact SquareAction.ademAt_of_lt hn v
    by_cases ha : a = 0
    · subst a
      exact SquareAction.ademAt_zero _ b n v
    apply (universalAdem_iff_pointed a b n).1 _ X x v
    by_cases h1 : a = 1
    · subst a
      exact hone b n (by omega) (by omega)
    exact h a b n (by omega) hab (by omega) (by omega)

end HigherToposTheory.WielandTower
