module

public import HigherToposTheory.Chapter7.WielandTupleLeading

/-!
# Fibers of the square word profile

For the operation test in the prime-two approach to HTT Warning 7.2.2.31,
a symmetric function on labelled tuples must be constant on each profile.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

variable {n : ℕ}

-- Lowering turns the cumulative count at height k + 1 into the count at k.
-- At height zero, each unchanged coordinate accounts for one excess unit
-- when the lowered mass is doubled.
private theorem profile_counts (x y : Fin n → ℕ) (h : profile x = profile y) :
    mass x = mass y ∧ ∀ k : ℕ,
      (Finset.univ.filter fun i => x i ≤ k).card =
      (Finset.univ.filter fun i => y i ≤ k).card := by
  induction x using profile.induct generalizing y with
  | case1 =>
    by_cases hy : y = 0
    · subst y
      exact ⟨rfl, fun _ => rfl⟩
    · simp [profile_cons hy] at h
  | case2 x hx ih =>
    rw [profile_cons hx] at h
    by_cases hy : y = 0
    · simp [hy] at h
    rw [profile_cons hy, List.cons.injEq] at h
    obtain ⟨hm, hc⟩ := ih _ h.2
    have hmass : mass x = mass y := by
      have hx' : mass (lower x) ≤ mass x := mass_mono fun i => Nat.sub_le _ _
      have hy' : mass (lower y) ≤ mass y := mass_mono fun i => Nat.sub_le _ _
      omega
    refine ⟨hmass, ?_⟩
    intro k
    cases k with
    | zero =>
      have zeros (v : Fin n → ℕ) :
          mass v + (Finset.univ.filter fun i => v i ≤ 0).card = 2 * mass (lower v) := by
        unfold mass
        rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        cases hi : v i <;> simp [lower, hi, pow_succ, Nat.mul_comm]
      exact Nat.add_left_cancel ((zeros x).trans (by rw [hm, ← zeros y, hmass]))
    | succ k => simpa only [lower, Nat.sub_le_iff_le_add] using hc k

/-- Tuples with the same profile differ only by a permutation of their labels. -/
theorem profile_perm {n : ℕ} (x y : Fin n → ℕ) (h : profile x = profile y) :
    ∃ σ : Equiv.Perm (Fin n), y = x ∘ σ := by
  have hc := (profile_counts y x h.symm).2
  have he (k : ℕ) : Fintype.card {i // y i = k} = Fintype.card {i // x i = k} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    cases k with
    | zero => simpa using hc 0
    | succ k =>
      have split (v : Fin n → ℕ) :
          (Finset.univ.filter fun i => v i ≤ k).card +
          (Finset.univ.filter fun i => v i = k + 1).card =
          (Finset.univ.filter fun i => v i ≤ k + 1).card := by
        simp only [Finset.card_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> omega
      exact Nat.add_left_cancel ((split y).trans (by rw [hc, ← split x, hc]))
  let e := fun k => Fintype.equivOfCardEq (he k)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

end HigherToposTheory.WielandUnstableSquares
