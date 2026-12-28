module

public import HigherToposTheory.Chapter7.WielandSquareWords
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Inverse total square in a fixed output degree

For the polynomial extension problem in [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
we use one row of the inverse of the total square truncated through degree `D`.
The diagonal is the identity by the zeroth square law. In characteristic two,
solving for each earlier entry amounts to adding the positive-square terms.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- The component from degree `n` to degree `D` of the inverse total square,
extended by zero above the truncation. -/
noncomputable def inverseOp (D n : ℕ) : Operations n D := fun M =>
  if h : n = D then
    h ▸ (LinearMap.id : M.grade n →ₗ[ZMod 2] M.grade n)
  else if n < D then
    ∑ j ∈ (Finset.Icc 1 (D - n)).attach,
      (inverseOp D (n + j.val) M).comp (M.sq j.val n)
  else 0
termination_by D - n
decreasing_by
  have := (Finset.mem_Icc.mp j.property).1
  omega

theorem inverse_self (D : ℕ) (M : UnstableModule) (x : M.grade D) :
    inverseOp D D M x = x := by
  rw [inverseOp, dite_eq_left rfl]
  rfl

theorem inverse_step {D n : ℕ} (h : n < D) (M : UnstableModule) (x : M.grade n) :
    inverseOp D n M x =
      ∑ j ∈ Finset.Icc 1 (D - n), inverseOp D (n + j) M (M.sq j n x) := by
  rw [inverseOp, dite_eq_right h.ne, ite_eq_left h, LinearMap.sum_apply]
  exact Finset.sum_attach _ (fun j => inverseOp D (n + j) M (M.sq j n x))

theorem inverse_above {D n : ℕ} (h : D < n) : inverseOp D n = 0 := by
  funext M
  rw [inverseOp, dite_eq_right h.ne', ite_eq_right h.not_gt]
  rfl

/-- Morphisms commute with every entry of the inverse total square. -/
theorem inverse_natural (D : ℕ) {M N : UnstableModule} (f : M.Hom N) (n : ℕ)
    (x : M.grade n) :
    inverseOp D n N (f.map n x) = f.map D (inverseOp D n M x) := by
  rcases lt_trichotomy n D with h | rfl | h
  · rw [inverse_step h, inverse_step h, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← f.comm_sq]
    exact inverse_natural D f (n + j) (M.sq j n x)
  · rw [inverse_self, inverse_self]
  · simp [inverse_above h]
termination_by D - n
decreasing_by
  have := (Finset.mem_Icc.mp hj).1
  omega

end HigherToposTheory.WielandUnstableSquares
