module

public import HigherToposTheory.Chapter7.WielandOnePrimitives
public import HigherToposTheory.Chapter7.WielandPrimitiveStep
import HigherToposTheory.Chapter7.WielandDecomposableInduction
import HigherToposTheory.Chapter7.WielandSquareLow
import HigherToposTheory.Chapter7.WielandUnaryBelow

/-!
# Primitive unary operations from primitive square roots

For HTT Warning 7.2.2.31, both suspension and passage to a top-square
root lower the output degree. This gives a single induction for the
higher primitive hypothesis of `unary_generation_of_higher_primitives`.
-/

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)

/-- Assume the reverse suspension-kernel inclusion and primitive square roots
for nonzero decomposable primitives from twice the generator degree onward.
Then every primitive on a positive-degree coordinate is a sum of square words. -/
theorem primitive_roots
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (hr : ∀ n, 1 < n → ∀ k, n+n ≤ k → ∀ a : PointH (z n) k,
      UnaryPrimitive a → UnaryDecomposable n k a → a ≠ 0 →
      ∃ (j : ℕ) (b : PointH (z n) j) (e : j+j = k),
        UnaryPrimitive b ∧
        cast (congrArg (PointH (z n)) e)
          (pointSqLinear (z n) j j b) = a)
    (m : ℕ) (hm : 0 < m) (j : ℕ) (a : PointH (z m) j)
    (ha : UnaryPrimitive a) : UnarySquareSpan m j a := by
  induction j using Nat.strong_induction_on generalizing m with
  | ind j ih =>
    by_cases hj : j ≤ m
    · exact square_span_low hj a
    obtain _ | n := m
    · omega
    by_cases hn : n = 0
    · subst n
      exact one_primitive j (by omega) a ha
    obtain _ | k := j
    · omega
    refine primitive_step ha (ih k (by omega) n (by omega) _ (unarySuspension_primitive a)) ?_
    intro u hu hs
    have hd' := hd n (by omega) k (by omega) u hs
    by_cases hzero : u = 0
    · rw [hzero]
      exact .zero _
    have hlarge : (n+1) + (n+1) ≤ k+1 := by
      by_contra! hsmall
      exact hzero (decomposable_below_double (fun _ h => unary_below h) hsmall hd')
    obtain ⟨r, b, e, hb, he⟩ := hr (n+1) (by omega) (k+1) hlarge u hu hd' hzero
    have hroot := ih r (by omega) (n+1) hm b hb
    rw [← he]
    clear he
    generalize k + 1 = d at e ⊢
    subst d
    exact .square r hroot

end HigherToposTheory.WielandTower
