module

public import HigherToposTheory.Chapter7.WielandOnePrimitives
public import HigherToposTheory.Chapter7.WielandPrimitiveStep
public import HigherToposTheory.Chapter7.WielandSquareLow

/-!
# Primitive unary classes by induction on the generator degree

For HTT Warning 7.2.2.31, suspension lowers both degrees and always
produces a primitive class. Above the generator degree this leaves only
the primitive part of the suspension kernel to classify.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- If primitive classes in the higher suspension kernels are spanned by
square words, so are all primitive classes on every positive coordinate. -/
theorem primitive_induction
    (hk : ∀ n, 0 < n → ∀ k, n < k → ∀ u, UnaryPrimitive u →
      unarySuspension n k u = 0 → UnarySquareSpan (n+1) (k+1) u)
    (m : ℕ) (hm : 0 < m) (j : ℕ) (a : PointH (zeroVertex (ZMod 2) m) j)
    (ha : UnaryPrimitive a) : UnarySquareSpan m j a := by
  induction m generalizing j with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ n ih =>
    by_cases h : j ≤ n + 1
    · exact square_span_low h a
    obtain _ | k := j
    · omega
    by_cases hn : n = 0
    · subst n
      exact one_primitive _ (Nat.succ_pos _) a ha
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    exact primitive_step ha (ih hn' k _ (unarySuspension_primitive a))
      (hk n hn' k (by omega))

end HigherToposTheory.WielandTower
