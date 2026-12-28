module

public import HigherToposTheory.Chapter7.WielandMixedObstruction
import HigherToposTheory.Chapter7.WielandMixedOdd
import HigherToposTheory.Chapter7.WielandOneSquareWord
import HigherToposTheory.Chapter7.WielandOneAlternative

/-!
# Primitive test for the degree-one coordinate

For HTT Warning 7.2.2.31, primitive classification on K(ℤ/2,1) only
requires mixed tests for odd coefficients. In power-of-two degrees every
class belongs to the square span, without any detection hypothesis.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Repeated top squares suffice in every power-of-two degree. -/
theorem one_square_span (k : ℕ) (hk : ∃ r : ℕ, k = 2 ^ r)
    (a : PointH (zeroVertex (ZMod 2) 1) k) : UnarySquareSpan 1 k a := by
  obtain ⟨f, hf, h, he⟩ := one_square_word k hk
  rcases one_alternative f hf he a with rfl | rfl
  · exact .zero _
  · exact h

/-- Mixed tests in the chosen degree exclude primitive classes outside
the square span. -/
theorem one_primitive_test (k : ℕ) (hk : 0 < k)
    (ht : ∀ p, 0 < p → p < k → (k.choose p : ZMod 2) = 1 → Nonempty (MixedTest k p))
    (a : PointH (zeroVertex (ZMod 2) 1) k) (ha : UnaryPrimitive a) :
    UnarySquareSpan 1 k a := by
  by_cases h : ∃ r : ℕ, k = 2 ^ r
  · exact one_square_span k h a
  obtain ⟨p, hp, hpk, he⟩ := mixed_odd k hk h
  obtain ⟨T⟩ := ht p hp hpk he
  rw [T.primitive_zero hp hpk he a ha]
  exact .zero _

end HigherToposTheory.WielandTower
