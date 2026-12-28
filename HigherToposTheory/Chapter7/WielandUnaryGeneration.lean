module

public import HigherToposTheory.Chapter7.WielandOnePrimitives
public import HigherToposTheory.Chapter7.WielandUnaryLow

/-!
# Unary generation with the low degrees discharged

For HTT Warning 7.2.2.31 the induction now starts from the calculation
of pointed maps through the generator degree. In higher degrees the
degree-one primitive calculation handles the first suspension step.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Only the higher primitive calculation and the reverse suspension-kernel
inclusion remain as inputs to the single-coordinate generation argument. -/
theorem unary_generation_of_higher_primitives
    (hp : ∀ n, 1 < n → ∀ k, n < k → ∀ u : PointH (zeroVertex (ZMod 2) n) k,
      UnaryPrimitive u → UnarySquareSpan n k u)
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (m : ℕ) (hm : 0 < m) (j : ℕ) : ∀ a, UnaryGenerated m j a := by
  exact unary_generation_above_one unary_low hp hd m hm j

end HigherToposTheory.WielandTower
