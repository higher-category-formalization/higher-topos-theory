module

public import HigherToposTheory.Chapter7.WielandCartanScalar
public import HigherToposTheory.Chapter7.WielandCartanTensor

import all HigherToposTheory.Chapter7.WielandCartanScalar
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing the Adem relations by scalar rows

For the Cartan tensor in the Wieland example, fix the total increment of
two squares and evaluate their composite against a linear functional.
The resulting rows detect the Adem relations even in infinite-dimensional grades.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

local notation "F" => ZMod 2

/-- The inner square has index `q` and the output has degree `d + h`. -/
noncomputable def squareRow (M : SquareAction) (d h : ℕ) (x : M.grade d)
    (L : M.grade (d + h) →ₗ[F] F) (q : ℕ) : F :=
  L (sqTo M (d + q) (d + h) (M.sq q d x))

private theorem composite_eq_sqTo (M : SquareAction) (p q d e : ℕ)
    (he : d + q + p = e) (x : M.grade d) :
    M.composite p q d e he x = sqTo M (d + q) e (M.sq q d x) := by
  subst e
  exact (sqTo_add M (d + q) p _).symm

/-- Linear functionals on each output grade detect every Adem relation. -/
theorem adem_iff_rows (M : SquareAction) :
    M.Adem ↔ ∀ d h x L, CartanRel h (squareRow M d h x L) := by
  constructor
  · intro ha d h x L a b hab hlt
    unfold squareRow
    revert L
    rw [show d + h = d + b + a by omega]
    intro L
    rw [sqTo_add, ha a b hlt, map_sum]
    simp only [map_smul, smul_eq_mul, composite_eq_sqTo]
  · intro rows a b hlt d x
    specialize rows d (a + b) x
    unfold squareRow at rows
    rw [show d + (a + b) = d + b + a by omega] at rows
    apply Module.eval_apply_injective F
    apply LinearMap.ext
    intro L
    rw [Module.Dual.eval_apply, Module.Dual.eval_apply]
    simpa only [map_sum, map_smul, smul_eq_mul,
      composite_eq_sqTo, sqTo_add] using rows L a b rfl hlt

/-- On a monomial each of the two squares contributes a binomial coefficient. -/
theorem polynomial_row (d h q : ℕ) (hq : q ≤ h) :
    squareRow polynomial d h (monomial d) (LinearMap.id : F →ₗ[F] F) q =
      (d.choose q : F) * ((d + q).choose (h - q) : F) := by
  unfold squareRow
  rw [show d + h = d + q + (h - q) by omega, sqTo_add, sq_monomial, map_smul,
    sq_monomial]
  change (d.choose q : F) * (((d + q).choose (h - q) : F) * 1) = _
  rw [mul_one]

end HigherToposTheory.WielandUnstableSquares
