module

public import HigherToposTheory.Chapter7.WielandSmallTail
public import HigherToposTheory.Chapter7.WielandTripleBounds

/-!
# Reducing three squares with smaller Adem relations

For the reduction to powers of two in HTT Warning 7.2.2.31, both the initial
split of the left index and each positive correction give a triple of this form.
-/

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Expand the inner pair and then the new outer pair. The leading index now
dominates twice the sum of the tail indices, so `small_tail` finishes the reduction. -/
public theorem smaller_triple {M : SquareAction} {a b n r s : ℕ} (hs : SmallerAdem M a)
    (hab : a < 2 * b) (hrs : a = r + s) (hr : 0 < r) (hspos : 0 < s) (x : M.grade n) :
    M.sq r (n + b + s) (M.sq s (n + b) (M.sq b n x)) ∈ rawSpan M n (n + b + s + r) x := by
  have inner := hs s b (by omega) (by omega) n x
  unfold SquareAction.AdemAt at inner
  rw [inner, map_sum]
  simp only [map_smul]
  refine Submodule.sum_smul_mem _ _ fun j _ => ?_
  have hj : 2 * j.val ≤ s := by omega
  have outer := hs r (s + b - j.val) (by omega)
    (triple_bounds hrs hab hj (k := 0) (by omega)).1 (n + j.val) (M.sq j.val n x)
  unfold SquareAction.AdemAt at outer
  suffices ∀ d (h : n + j.val + (s + b - j.val) = d),
      M.sq r d (M.composite (s + b - j.val) j.val n d h x) ∈ rawSpan M n (d + r) x from
    this _ (by omega)
  intro d h
  subst d
  unfold SquareAction.composite
  rw [outer]
  refine Submodule.sum_smul_mem _ _ fun k _ => ?_
  obtain ⟨_, _, hm, he⟩ := triple_bounds hrs hab hj (k := k.val) (by omega)
  suffices ∀ e (h : n + j.val + k.val + (r + (s + b - j.val) - k.val) = e),
      M.composite (r + (s + b - j.val) - k.val) k.val (n + j.val) e h (M.sq j.val n x) ∈
        rawSpan M n e x from this _ (by omega)
  intro e h
  subst e
  exact small_tail hs (by omega) (by omega) (hm.trans_eq he) x

end HigherToposTheory.WielandTower
