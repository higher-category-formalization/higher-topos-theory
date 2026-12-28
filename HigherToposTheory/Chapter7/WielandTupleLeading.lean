module

public import HigherToposTheory.Chapter7.WielandTupleSquares

/-!
# Leading tuples for admissible square words

In the polynomial detector for the prime-two approach to HTT Warning 7.2.2.31,
words are written in composition order, with the outermost square first.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Positive square indices with each index at least twice its successor. -/
def Admissible : List ℕ → Prop
  | [] => True
  | a :: w => 0 < a ∧ 2 * w.headD 0 ≤ a ∧ Admissible w

/-- The outer square satisfies instability after the tail acts in degree `n`. -/
def Fits (n : ℕ) (w : List ℕ) : Prop := w.headD 0 ≤ n + w.tail.sum

variable {n : ℕ}

/-- Undo one doubling on every coordinate of positive height. -/
def lower (v : Fin n → ℕ) : Fin n → ℕ := fun i => v i - 1

/-- Record the mass lost at each lowering, starting with the outermost square. -/
def profile (v : Fin n → ℕ) : List ℕ :=
  if _ : v = 0 then []
  else (mass v - mass (lower v)) :: profile (lower v)
termination_by mass v
decreasing_by
  rename_i h
  apply mass_strictMono
  refine lt_of_le_of_ne (fun i => Nat.sub_le (v i) 1) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  change v i ≠ 0 at hi
  exact fun he => (Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.one_pos).ne (congrFun he i)

@[simp] theorem profile_zero (n : ℕ) : profile (0 : Fin n → ℕ) = [] := by
  rw [profile, dite_eq_left rfl]

theorem profile_cons {v : Fin n → ℕ} (h : v ≠ 0) :
    profile v = (mass v - mass (lower v)) :: profile (lower v) := by
  rw [profile, dite_eq_right h]

theorem profile_headD (v : Fin n → ℕ) :
    (profile v).headD 0 = mass v - mass (lower v) := by
  by_cases h : v = 0
  · subst v
    rw [profile_zero, show lower (0 : Fin n → ℕ) = 0 from rfl, Nat.sub_self]
    rfl
  · rw [profile_cons h]
    rfl

-- Doubling the lowered tuple restores every positive height, but adds
-- one extra unit of mass at each zero.
private theorem mass_add_zeros (v : Fin n → ℕ) :
    mass v + (Finset.univ.filter fun i => v i = 0).card = 2 * mass (lower v) := by
  unfold mass
  rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h : v i <;> simp [lower, h, pow_succ, Nat.mul_comm]

-- Leave exactly `mass u - a` zeros untouched and raise every other height.
private theorem exists_raise (u : Fin n → ℕ) (a : ℕ)
    (hmin : 2 * (profile u).headD 0 ≤ a) (hmax : a ≤ mass u) :
    ∃ v : Fin n → ℕ, lower v = u ∧ mass v = mass u + a := by
  rw [profile_headD] at hmin
  have hcard : mass u - a ≤ (Finset.univ.filter fun i => u i = 0).card := by
    have := mass_add_zeros u
    omega
  obtain ⟨s, hs, hsize⟩ := Finset.exists_subset_card_eq hcard
  let v := fun i => if i ∈ s then 0 else u i + 1
  have hl : lower v = u := by
    funext i
    by_cases hi : i ∈ s
    · simp [lower, v, hi, (Finset.mem_filter.mp (hs hi)).2]
    · simp [lower, v, hi]
  have hz : (Finset.univ.filter fun i => v i = 0) = s := by
    ext i
    simp [v]
  refine ⟨v, hl, ?_⟩
  have hm := mass_add_zeros v
  rw [hl, hz, hsize] at hm
  omega

/-- Every admissible word allowed by instability has a labelled leading tuple
in the output degree, including the empty word in degree zero. -/
theorem exists_profile {w : List ℕ} (ha : Admissible w) (hf : Fits n w) :
    ∃ v : Fin n → ℕ, mass v = n + w.sum ∧ profile v = w := by
  induction w with
  | nil => exact ⟨0, by simp [mass], profile_zero n⟩
  | cons a w ih =>
    rw [Admissible] at ha
    obtain ⟨ha, hmin, hw⟩ := ha
    change a ≤ n + w.sum at hf
    have ht : Fits n w := by
      cases w with
      | nil => simp [Fits]
      | cons b w =>
        change 2 * b ≤ a at hmin
        change b ≤ n + w.sum
        rw [List.sum_cons] at hf
        omega
    obtain ⟨u, hu, hp⟩ := ih hw ht
    obtain ⟨v, hl, hm⟩ := exists_raise u a (by rwa [hp]) (by rwa [hu])
    refine ⟨v, by rw [List.sum_cons]; omega, ?_⟩
    have hv : v ≠ 0 := by
      intro he
      have heq : v = u := by rw [← hl, he]; rfl
      rw [heq] at hm
      omega
    rw [profile_cons hv, hl, hp, hm, Nat.add_sub_cancel_left]

end HigherToposTheory.WielandUnstableSquares
