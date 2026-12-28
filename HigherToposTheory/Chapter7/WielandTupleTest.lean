module

public import HigherToposTheory.Chapter7.WielandSquareWords
public import HigherToposTheory.Chapter7.WielandTupleLeading

/-!
# Triangular coefficients of square words on labelled tuples

For the prime-two approach to HTT Warning 7.2.2.31, evaluate a word on the
degree-`n` product of the `n` variables. The profile records the largest possible
outer square and then repeats this calculation on the unique minimal predecessor.
This test works for every positive word, before imposing admissibility.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

variable {n D : ℕ} {w : List ℕ}

private theorem lower_le_of_reaches {x y : Fin n → ℕ} (hr : Reaches x y) :
    lower y ≤ x := by
  intro i
  change y i - 1 ≤ x i
  have := hr i
  omega

private theorem profile_sum_step {d k : ℕ} (hk : 0 < k) (y : Level n (d + k))
    (f : Level n d → ZMod 2) (c : ZMod 2)
    (hc : (profile y.val < k :: w ∧ c = 0) ∨ (profile y.val = k :: w ∧ c = 1))
    (ih : ∀ x : Level n d,
      (profile x.val < w ∧ c = 0) ∨ (profile x.val = w ∧ c = 1) → f x = c) :
    (tupleAction n).sq k d f y = c := by
  classical
  rw [tuple_sq_apply]
  have hy := y.property
  by_cases hlt : mass y.val - mass (lower y.val) < k
  · have hc0 : c = 0 := by
      rcases hc with h | h
      · exact h.2
      · rw [← profile_headD, h.1, List.headD_cons] at hlt
        exact (Nat.lt_irrefl k hlt).elim
    rw [hc0]
    apply Finset.sum_eq_zero
    intro x _
    apply ite_eq_right
    intro hr
    have hmin := mass_mono (lower_le_of_reaches hr)
    have hx := x.property
    omega
  have hn : y.val ≠ 0 := by
    intro he
    rw [← profile_headD, he, profile_zero, List.headD_nil] at hlt
    exact hlt hk
  rw [profile_cons hn, List.cons_lt_cons_iff, List.cons.injEq] at hc
  simp only [hlt, false_or, and_assoc, ← and_or_left] at hc
  obtain ⟨he, ht⟩ := hc
  let z : Level n d := ⟨lower y.val, by omega⟩
  have hz : Reaches z.val y.val := by
    intro i
    change y.val i = y.val i - 1 ∨ y.val i = y.val i - 1 + 1
    omega
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _), ite_eq_left hz]
  · exact ih z ht
  intro x _ hne
  apply ite_eq_right
  intro hr
  have hstrict : z.val < x.val :=
    lt_of_le_of_ne (lower_le_of_reaches hr) (fun e => hne (Subtype.ext e.symm))
  exact (mass_strictMono hstrict).ne (z.property.trans x.property.symm)

private theorem word_profile_coeff (h : (tupleAction n).Adem)
    (hw : ∀ a ∈ w, 0 < a) (hd : n + w.sum = D) (y : Level n D) (c : ZMod 2)
    (hc : (profile y.val < w ∧ c = 0) ∨ (profile y.val = w ∧ c = 1)) :
    word n D w ⟨tupleAction n, h⟩ (fun _ => 1) y = c := by
  induction w generalizing D with
  | nil =>
    simp only [List.sum_nil, Nat.add_zero] at hd
    subst D
    rw [word_nil]
    exact (hc.resolve_left (fun e => List.not_lt_nil _ e.1)).2.symm
  | cons k w ih =>
    rw [List.sum_cons, Nat.add_comm k, ← Nat.add_assoc] at hd
    subst D
    obtain ⟨hk, hw⟩ := List.forall_mem_cons.mp hw
    rw [word_cons]
    apply profile_sum_step hk y _ c hc
    exact fun x => ih hw rfl x

/-- A positive word has zero coefficient at every lexicographically smaller profile. -/
theorem word_apply_eq_zero_of_profile_lt {n D : ℕ} {w : List ℕ}
    (h : (tupleAction n).Adem) (hw : ∀ a ∈ w, 0 < a) (hd : n + w.sum = D)
    (y : Level n D) (hlt : profile y.val < w) :
    word n D w ⟨tupleAction n, h⟩ (fun _ => 1) y = 0 :=
  word_profile_coeff h hw hd y 0 (.inl ⟨hlt, rfl⟩)

/-- Each labelling with the prescribed profile has coefficient one. -/
theorem word_apply_eq_one_of_profile_eq {n D : ℕ} {w : List ℕ}
    (h : (tupleAction n).Adem) (hw : ∀ a ∈ w, 0 < a) (hd : n + w.sum = D)
    (y : Level n D) (heq : profile y.val = w) :
    word n D w ⟨tupleAction n, h⟩ (fun _ => 1) y = 1 :=
  word_profile_coeff h hw hd y 1 (.inr ⟨heq, rfl⟩)

end HigherToposTheory.WielandUnstableSquares
