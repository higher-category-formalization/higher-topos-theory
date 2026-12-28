module

public import HigherToposTheory.Chapter7.WielandCartanTensor

/-!
# Pure tensors in the polynomial Cartan action

In total degree `d`, coordinate `b` represents the summand `t^(d-b) ⊗ M_b`.
The block formula determines all output coordinates, including those outside
the range of the Cartan sum.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- Send `x` to the pure tensor `t^(d-b) ⊗ x`. -/
def tensorPure (M : SquareAction) (d : ℕ) (b : Fin (d + 1)) :
    M.grade b.val →ₗ[F] TensorGrade M d :=
  LinearMap.single F (fun i : Fin (d + 1) => M.grade i.val) b

/-- Extract the coefficient of `t^(d-b)`. -/
def tensorProj (M : SquareAction) (d : ℕ) (b : Fin (d + 1)) :
    TensorGrade M d →ₗ[F] M.grade b.val :=
  LinearMap.proj b

/-- Every homogeneous tensor is the sum of its pure components. -/
theorem sum_tensorPure (M : SquareAction) (d : ℕ) (x : TensorGrade M d) :
    ∑ b, tensorPure M d b (x b) = x :=
  LinearMap.sum_single_apply (fun i : Fin (d + 1) => M.grade i.val) x

/-- A square on a pure tensor selects one column of the Cartan action. -/
theorem tensorSq_pure (M : SquareAction) (k d : ℕ) (b : Fin (d + 1))
    (x : M.grade b.val) (c : Fin (d + k + 1)) :
    tensorSq M k d (tensorPure M d b x) c = tensorBlock M d k b.val c.val x := by
  rw [tensorSq_apply, tensorPure, LinearMap.single_apply, Fintype.sum_eq_single b]
  · rw [Pi.single_eq_same]
  · intro i hi
    rw [Pi.single_eq_of_ne hi, map_zero]

/-- In the term where `Sq^j` acts on `x`, the polynomial factor contributes
the binomial coefficient for `Sq^(k-j)` on `t^(d-b)`. -/
theorem tensorProj_tensorSq_pure (M : SquareAction) (k d : ℕ) (b : Fin (d + 1))
    (x : M.grade b.val) (j : ℕ) (hj : j ≤ k) :
    tensorProj M (d + k) ⟨b.val + j, by omega⟩ (tensorSq M k d (tensorPure M d b x)) =
      ((d - b.val).choose (k - j) : F) • M.sq j b.val x := by
  rw [tensorProj, LinearMap.proj_apply, tensorSq_pure]
  simp [tensorBlock, hj, sqTo_add]

end HigherToposTheory.WielandUnstableSquares
