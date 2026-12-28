module

public import HigherToposTheory.Chapter7.WielandCartanTensor

/-!
# Rows of two successive Cartan squares

For the polynomial tensor in the Wieland example (HTT Warning 7.2.2.31),
fix the input and output grades of the second factor and sum over its
intermediate grade.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The scalar row of a pair of Cartan squares with total increment `h`,
evaluated on the block from grade `b` to grade `c`. -/
noncomputable def blockRow (M : SquareAction) (d h b c : ℕ) (x : M.grade b)
    (L : M.grade c →ₗ[F] F) (q : ℕ) : F :=
  ∑ r : Fin (d + q + 1), L (tensorBlock M (d + q) (h - q) r.val c
    (tensorBlock M d q b r.val x))

private theorem summand_eq_zero (M : SquareAction) (d h b c r : ℕ) (x : M.grade b)
    (L : M.grade c →ₗ[F] F) (q : ℕ)
    (hoff : ¬ ((b ≤ r ∧ r - b ≤ q) ∧ (r ≤ c ∧ c - r ≤ h - q))) :
    L (tensorBlock M (d + q) (h - q) r c (tensorBlock M d q b r x)) = 0 := by
  by_cases hr : b ≤ r ∧ r - b ≤ q
  · rw [tensorBlock, ite_eq_right (fun hc => hoff ⟨hr, hc⟩), LinearMap.zero_apply, map_zero]
  · simp only [tensorBlock, ite_eq_right hr, LinearMap.zero_apply, map_zero]

/-- The two increments cannot carry the second factor outside the total band. -/
theorem blockRow_eq_zero (M : SquareAction) (d h b c : ℕ) (x : M.grade b)
    (L : M.grade c →ₗ[F] F) (q : ℕ) (hq : q ≤ h) (hoff : ¬ (b ≤ c ∧ c - b ≤ h)) :
    blockRow M d h b c x L q = 0 := by
  apply Finset.sum_eq_zero
  intro r _
  exact summand_eq_zero M d h b c r.val x L q (by omega)

/-- Index the intermediate grade by the increment `j` in the second factor.
The first factor takes the complementary increment `q - j`. -/
theorem blockRow_sum (M : SquareAction) (d h b l : ℕ) (hb : b ≤ d) (x : M.grade b)
    (L : M.grade (b + l) →ₗ[F] F) (q : ℕ) (hq : q ≤ h) :
    blockRow M d h b (b + l) x L q =
      ∑ j ∈ Finset.range (l + 1), if j ≤ q ∧ q - j ≤ h - l then
        L (tensorBlock M (d + q) (h - q) (b + j) (b + l)
          (tensorBlock M d q b (b + j) x)) else 0 := by
  rw [blockRow, Fin.sum_univ_eq_sum_range (fun r =>
    L (tensorBlock M (d + q) (h - q) r (b + l) (tensorBlock M d q b r x))),
    ← Finset.sum_filter]
  symm
  refine Finset.sum_of_injOn (b + ·) (fun _ _ _ _ he => Nat.add_left_cancel he) ?_ ?_
    (fun _ _ => rfl)
  · intro j hj
    obtain ⟨_, hjq, _⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add hb hjq))
  · intro r _ hr
    apply summand_eq_zero
    intro hs
    apply hr
    refine ⟨r - b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Nat.add_sub_of_le hs.1.1⟩ <;> omega

end HigherToposTheory.WielandUnstableSquares
