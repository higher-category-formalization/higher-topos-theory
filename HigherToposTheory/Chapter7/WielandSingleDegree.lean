module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.LinearAlgebra.Pi

/-!
# A coefficient concentrated in one degree

For the specialization following [Strom, Lemma 17(e)](https://www.impan.pl/shop/en/publication/transaction/download/product/88690),
the coefficient has a single generator in degree `n`. Indexing coordinates by
proofs of `k = n` gives the zero space in every other degree. The positive
squares act by zero, independently of the polynomial square action.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

/-- The underlying graded space with identity in square degree zero. -/
def singleAction (n : ℕ) : SquareAction where
  grade k := PLift (k = n) → ZMod 2
  sq
    | 0, _ => LinearMap.id
    | _ + 1, _ => 0
  sq_zero _ _ := rfl
  unstable := by
    rintro (_ | i) k h x
    · omega
    · rfl

private theorem singleAction_sq_pos (n i k : ℕ) (hi : 0 < i) :
    (singleAction n).sq i k = 0 := by
  cases i with
  | zero => omega
  | succ => rfl

private theorem singleAction_composite (n a b k d : ℕ) (h : k + b + a = d)
    (ha : 0 < a) (x : (singleAction n).grade k) :
    (singleAction n).composite a b k d h x = 0 := by
  subst d
  unfold SquareAction.composite
  rw [singleAction_sq_pos n a _ ha]
  rfl

/-- The unstable module on one class in degree `n`, with trivial positive squares. -/
def single (n : ℕ) : UnstableModule where
  toSquareAction := singleAction n
  adem := by
    intro a b hab k x
    rw [singleAction_sq_pos n b k (by omega), LinearMap.zero_apply, map_zero]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [singleAction_composite n _ _ _ _ _ (by omega), smul_zero]

/-- Every positive square vanishes, including those landing in degree `n`. -/
theorem single_sq_pos (n i k : ℕ) (hi : 0 < i) : (single n).sq i k = 0 :=
  singleAction_sq_pos n i k hi

theorem single_finite (n k : ℕ) : Finite ((single n).grade k) :=
  inferInstanceAs (Finite (PLift (k = n) → ZMod 2))

theorem single_off (n k : ℕ) (h : k ≠ n) : Subsingleton ((single n).grade k) :=
  ⟨fun _ _ => funext fun e => (h e.down).elim⟩

theorem single_above (n k : ℕ) (h : n < k) : Subsingleton ((single n).grade k) :=
  single_off n k h.ne'

/-- Read the unique coordinate in the supporting degree. -/
def singleEquiv (n : ℕ) : (single n).grade n ≃ₗ[ZMod 2] ZMod 2 :=
  letI : Unique (PLift (n = n)) := ⟨⟨⟨rfl⟩⟩, fun _ => Subsingleton.elim _ _⟩
  LinearEquiv.funUnique (PLift (n = n)) (ZMod 2) (ZMod 2)

/-- The generator corresponding to the unit of the prime field. -/
def singleClass (n : ℕ) : (single n).grade n := (singleEquiv n).symm 1

@[simp] theorem singleEquiv_singleClass (n : ℕ) : singleEquiv n (singleClass n) = 1 :=
  (singleEquiv n).apply_symm_apply 1

theorem singleClass_ne_zero (n : ℕ) : singleClass n ≠ 0 := by
  intro h
  have he := singleEquiv_singleClass n
  rw [h, map_zero] at he
  exact zero_ne_one he

end HigherToposTheory.WielandUnstableSquares.TensorResolution
