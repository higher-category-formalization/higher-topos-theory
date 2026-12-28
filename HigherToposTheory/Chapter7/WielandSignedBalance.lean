module

public import HigherToposTheory.Chapter7.WielandSignedExpandA
public import HigherToposTheory.Chapter7.WielandSignedExpandB
public import HigherToposTheory.Chapter7.WielandSignedExterior

/-!
# The signed self-cup differential

The two factor expansions count every deletion. Subtracting the deletions in
the overlap leaves exactly the terms of the coboundary.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The two orders of the faces contribute twice or cancel according to parity. -/
public theorem self_sign_factor {n k : ℕ} (h : k + 1 ≤ n) :
    (-1 : ℤ) ^ (n - (k + 1)) * (1 - (-1 : ℤ) ^ (n - k)) =
      if Even (n - (k + 1)) then 2 else 0 := by
  rw [show n - k = n - (k + 1) + 1 by omega, pow_succ, neg_one_pow_eq_ite]
  split <;> decide

/-- The signed self-cup coboundary is the sum of the factor terms less the overlap. -/
public theorem signed_balance {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
    (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m) :
    cobdry (signedCup hN a a) β =
      signedCup (p := n + 1) (q := n) (k := k) (N := N + 1) (by omega) (cobdry a) a β +
      (-1 : ℤ) ^ (n - k) *
        signedCup (p := n) (q := n + 1) (k := k) (N := N + 1) (by omega) a (cobdry a) β -
      ∑ I, ∑ v, if v ∈ I then signedA hN a β I v + signedB hN a β I v else 0 := by
  rw [signed_exterior hN a β, signed_expand_a hN a β, signed_expand_b hN a β,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv]

end HigherToposTheory.WielandTower
