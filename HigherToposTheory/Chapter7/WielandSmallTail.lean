module

public import HigherToposTheory.Chapter7.WielandRawSpan
public import HigherToposTheory.Chapter7.WielandSmallerAdem
import HigherToposTheory.Chapter7.WielandNormalThree
import HigherToposTheory.Chapter7.WielandTripleBounds

/-!
# Normalizing a triple with a small tail

In the reduction to powers of two for HTT Warning 7.2.2.31, the outer square
dominates twice the total index of the inner pair. Expanding that pair once
therefore suffices, using only the Adem relation at its left index.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- A triple belongs to the admissible span if the tail has total index at
most half the outer index and its left index is in the induction range. -/
public theorem small_tail {M : SquareAction} {a n u k j : ℕ}
    (hs : SmallerAdem M a) (hka : k < a) (hu : 0 < u) (hm : 2 * (k + j) ≤ u)
    (x : M.grade n) :
    M.sq u (n + j + k) (M.sq k (n + j) (M.sq j n x)) ∈ rawSpan M n (n + j + k + u) x := by
  by_cases hj : 2 * j ≤ k
  · exact normal_three M hu (by omega) hj x
  have hkj : k < 2 * j := Nat.lt_of_not_ge hj
  have h := hs k j hka hkj n x
  unfold SquareAction.AdemAt at h
  rw [h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨hl, _⟩ := tail_bounds (l := l.val) hkj (by omega)
  have term (d : ℕ) (hd : n + l.val + (k + j - l.val) = d) :
      M.sq u d (M.composite (k + j - l.val) l.val n d hd x) ∈ rawSpan M n (d + u) x := by
    subst d
    exact normal_three M hu (by omega) hl x
  exact term _ _

end HigherToposTheory.WielandTower
