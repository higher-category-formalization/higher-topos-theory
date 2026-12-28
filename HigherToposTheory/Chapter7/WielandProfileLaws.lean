module

public import HigherToposTheory.Chapter7.WielandTupleLeading
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Square words from labelled tuples

For the prime-two approach to HTT Warning 7.2.2.31, every tuple gives an
admissible test word in its own degree. This is the converse to `exists_profile`.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

variable {n : ℕ}

private theorem mass_lower_lt {v : Fin n → ℕ} (hv : v ≠ 0) :
    mass (lower v) < mass v := by
  apply mass_strictMono
  refine lt_of_le_not_ge (fun i => Nat.sub_le (v i) 1) fun h => hv ?_
  funext i
  have hi : v i ≤ v i - 1 := h i
  change v i = 0
  omega

-- At heights ≥ 2 the first loss is twice the second. At lower heights
-- the second loss vanishes. Move the subtractions across before summing.
private theorem double_loss_le (v : Fin n → ℕ) :
    2 * (mass (lower v) - mass (lower (lower v))) ≤ mass v - mass (lower v) := by
  suffices 3 * mass (lower v) ≤ mass v + 2 * mass (lower (lower v)) by omega
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold lower
  match v i with
  | 0 | 1 => decide
  | k + 2 =>
    change 3 * 2 ^ (k + 1) ≤ 2 ^ (k + 2) + 2 * 2 ^ k
    simp only [pow_succ]
    omega

/-- The successive losses of mass form an admissible square word. -/
theorem profile_admissible (v : Fin n → ℕ) : Admissible (profile v) := by
  induction v using profile.induct with
  | case1 => simp [Admissible]
  | case2 v hv ih =>
    rw [profile_cons hv, Admissible, profile_headD]
    exact ⟨Nat.sub_pos_of_lt (mass_lower_lt hv), double_loss_le v, ih⟩

/-- The profile raises degree `n` to the mass of the tuple. -/
theorem profile_sum (v : Fin n → ℕ) : n + (profile v).sum = mass v := by
  induction v using profile.induct with
  | case1 => simp [mass]
  | case2 v hv ih =>
    rw [profile_cons hv, List.sum_cons]
    have := mass_lower_lt hv
    omega

/-- The outermost square is allowed in the degree reached by the tail. -/
theorem profile_fits (v : Fin n → ℕ) : Fits n (profile v) := by
  by_cases hv : v = 0
  · simp [hv, Fits]
  have hr : Reaches (lower v) v := by
    intro i
    unfold lower
    omega
  rw [profile_cons hv, Fits, List.headD_cons, List.tail_cons, profile_sum]
  have := hr.mass_le_double
  omega

/-- The profile contains no identity squares. -/
theorem profile_pos (v : Fin n → ℕ) : ∀ a ∈ profile v, 0 < a := by
  induction v using profile.induct with
  | case1 => simp
  | case2 v hv ih =>
    rw [profile_cons hv, List.forall_mem_cons]
    exact ⟨Nat.sub_pos_of_lt (mass_lower_lt hv), ih⟩

end HigherToposTheory.WielandUnstableSquares
