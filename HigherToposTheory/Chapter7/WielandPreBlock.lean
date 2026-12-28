module

public import HigherToposTheory.Chapter7.WielandCartanTensor
public import HigherToposTheory.Chapter7.WielandOperationNaturality

/-!
# Precomposition with a Cartan block

In the tensor extension argument for HTT Warning 7.2.2.31, precomposition
with a Cartan block takes operations on the output grade back to operations
on the input grade. The polynomial factor supplies the binomial coefficient.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Precompose with the block from grade `b` to grade `c` of the second factor. -/
noncomputable def preBlock (d k b c l : ℕ) : OpSpan c l →ₗ[ZMod 2] OpSpan b l :=
  if h : b ≤ c ∧ c - b ≤ k then
    ((d - b).choose (k - (c - b)) : ZMod 2) •
      (Nat.add_sub_of_le h.1 ▸ preSq b (c - b) l)
  else 0

theorem preBlock_add (d k b j l : ℕ) (hj : j ≤ k) (T : OpSpan (b + j) l) :
    preBlock d k b (b + j) l T =
      ((d - b).choose (k - j) : ZMod 2) • preSq b j l T := by
  rw [preBlock, dite_eq_left (by omega), LinearMap.smul_apply]
  suffices ∀ i (h : b + i = b + j),
      ((d - b).choose (k - i) : ZMod 2) •
        (h ▸ preSq b i l : OpSpan (b + j) l →ₗ[ZMod 2] OpSpan b l) T =
      ((d - b).choose (k - j) : ZMod 2) • preSq b j l T from
    this _ (Nat.add_sub_of_le (Nat.le_add_right b j))
  intro i h
  obtain rfl := Nat.add_left_cancel h
  rfl

theorem preBlock_zero (d k b c l : ℕ) (h : ¬ (b ≤ c ∧ c - b ≤ k)) :
    preBlock d k b c l = 0 := by
  rw [preBlock, dite_eq_right h]

/-- Evaluation agrees with applying the Cartan block before the operation. -/
theorem preBlock_apply (d k b c l : ℕ) (T : OpSpan c l) (M : UnstableModule)
    (x : M.grade b) :
    (preBlock d k b c l T).val M x = T.val M (tensorBlock M.toSquareAction d k b c x) := by
  by_cases h : b ≤ c ∧ c - b ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [preBlock_add d k b j l (by omega), tensorBlock, ite_eq_left h,
      Nat.add_sub_cancel_left, LinearMap.smul_apply, sqTo_add, map_smul]
    exact congrArg (((d - b).choose (k - j) : ZMod 2) • ·) (preSq_apply b j l T M x)
  · rw [preBlock_zero d k b c l h, tensorBlock, ite_eq_right h, LinearMap.zero_apply,
      LinearMap.zero_apply, map_zero]
    rfl

end HigherToposTheory.WielandUnstableSquares
