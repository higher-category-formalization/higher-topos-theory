module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.LinearAlgebra.Pi

/-!
# Cartan squares on the polynomial tensor

In total degree `d`, coordinate `b` records the coefficient of `t^(d-b)` in
`𝔽₂[t] ⊗ M`. The Cartan formula splits a square between the polynomial
and this coefficient. This construction on the Sullivan route to HTT
Warning 7.2.2.31 needs only a square action on `M`.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The square with prescribed target degree, zero below the source. -/
def sqTo (M : SquareAction) (b c : ℕ) : M.grade b →ₗ[F] M.grade c :=
  if h : b ≤ c then Nat.add_sub_of_le h ▸ M.sq (c - b) b else 0

theorem sqTo_add (M : SquareAction) (b j : ℕ) (x : M.grade b) :
    sqTo M b (b + j) x = M.sq j b x := by
  unfold sqTo
  rw [dite_eq_left (Nat.le_add_right b j)]
  suffices ∀ i (h : b + i = b + j),
      (h ▸ M.sq i b : M.grade b →ₗ[F] M.grade (b + j)) x = M.sq j b x from
    this _ (Nat.add_sub_of_le (Nat.le_add_right b j))
  intro i h
  obtain rfl := Nat.add_left_cancel h
  rfl

/-- The homogeneous part of total degree `d`, indexed by degree in `M`. -/
abbrev TensorGrade (M : SquareAction) (d : ℕ) := ∀ b : Fin (d + 1), M.grade b.val

/-- The entry from degree `b` to degree `c` in the matrix of the Cartan square. -/
def tensorBlock (M : SquareAction) (d k b c : ℕ) : M.grade b →ₗ[F] M.grade c :=
  if b ≤ c ∧ c - b ≤ k then
    ((d - b).choose (k - (c - b)) : F) • sqTo M b c
  else 0

/-- Sum the contributions of all input coordinates to each output coordinate. -/
def tensorSq (M : SquareAction) (k d : ℕ) : TensorGrade M d →ₗ[F] TensorGrade M (d + k) :=
  LinearMap.pi fun c => ∑ b : Fin (d + 1),
    (tensorBlock M d k b.val c.val).comp (LinearMap.proj b)

theorem tensorSq_apply (M : SquareAction) (k d : ℕ) (x : TensorGrade M d)
    (c : Fin (d + k + 1)) :
    tensorSq M k d x c = ∑ b : Fin (d + 1), tensorBlock M d k b.val c.val (x b) := by
  simp [tensorSq, LinearMap.sum_apply]

/-- The Cartan square action on `𝔽₂[t] ⊗ M`. -/
def tensorAction (M : SquareAction) : SquareAction where
  grade := TensorGrade M
  sq := tensorSq M
  sq_zero d x := by
    funext c
    rw [tensorSq_apply, Finset.sum_eq_single c]
    · have h : sqTo M c.val c.val (x c) = x c :=
        (sqTo_add M c.val 0 (x c)).trans (M.sq_zero _ _)
      simp [tensorBlock, h]
    · intro b _ hbc
      have h : ¬ (b.val ≤ c.val ∧ c.val - b.val ≤ 0) := by omega
      simp only [tensorBlock, ite_eq_right h, LinearMap.zero_apply]
    · simp
  unstable := by
    intro k d hdk x
    funext c
    rw [tensorSq_apply, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro b _
    unfold tensorBlock
    split
    · rename_i h
      by_cases hp : d - b.val < k - (c.val - b.val)
      · simp [Nat.choose_eq_zero_of_lt hp]
      · have hm : b.val < c.val - b.val := by omega
        have hs : sqTo M b.val c.val (x b) = 0 := by
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h.1
          generalize c.val = n at hj hm ⊢
          subst n
          rw [Nat.add_sub_cancel_left] at hm
          exact (sqTo_add M _ j _).trans (M.unstable hm _)
        simp [hs]
    · simp

end HigherToposTheory.WielandUnstableSquares
