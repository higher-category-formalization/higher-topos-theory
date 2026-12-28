module

import HigherToposTheory.Chapter7.WielandCartanPure
import HigherToposTheory.Chapter7.WielandCartanPositive
import Mathlib.Tactic.FinCases

/-!
# Cartan squares on two polynomial factors

Coordinate `b` in total degree `d` records the coefficient of
`t^(d-b) ⊗ t^b`. Comparing whole vectors also checks the vanishing coordinates.
-/

namespace HigherToposTheory.WielandUnstableSquares

-- Only the mixed term Sq¹ ⊗ Sq¹ survives in Sq²(t ⊗ t).
private theorem mixedSquare : tensorSq polynomial 2 2 (tensorPure polynomial 2 1 (monomial 1)) =
    tensorPure polynomial 4 2 (monomial 2) := by
  funext c
  rw [tensorSq_pure]
  fin_cases c <;> rfl

-- Sq¹(t ⊗ t) has two distinct terms, t² ⊗ t and t ⊗ t².
example : tensorSq polynomial 1 2 (tensorPure polynomial 2 1 (monomial 1)) =
    tensorPure polynomial 3 1 (monomial 1) + tensorPure polynomial 3 2 (monomial 2) := by
  funext c
  rw [tensorSq_pure]
  fin_cases c <;> rfl

-- In total degree zero the sole coordinate survives exactly for Sq⁰.
example : tensorSq polynomial 0 0 (tensorPure polynomial 0 0 (monomial 0)) 0 = monomial 0 ∧
    ∀ k : ℕ, tensorSq polynomial (k + 1) 0 (tensorPure polynomial 0 0 (monomial 0)) = 0 := by
  constructor
  · rw [tensorSq_pure]
    rfl
  · intro k
    exact (tensorAction polynomial).unstable (Nat.succ_pos k) _

-- The positive summand excludes the unit, even though Sq⁰ fixes it.
example : tensorPure polynomial 0 0 (monomial 0) ∉ positiveTensorGrade polynomial 0 := by
  rw [mem_positiveTensorGrade]
  exact one_ne_zero (α := ZMod 2)

-- Project t ⊗ t + 1 ⊗ t², take the square in the positive summand, then
-- include it back. The discarded term would have contributed 1 ⊗ t⁴.
example : (positiveTensorInclusion polynomial).map 4
    ((positiveTensorAction polynomial).sq 2 2
      ((positiveTensorProjection polynomial).map 2
        (tensorPure polynomial 2 1 (monomial 1) + tensorPure polynomial 2 2 (monomial 2)))) =
    tensorPure polynomial 4 2 (monomial 2) := by
  refine ((positiveTensorInclusion polynomial).comm_sq 2 2 _).trans ?_
  have h : (positiveTensorInclusion polynomial).map 2
      ((positiveTensorProjection polynomial).map 2
        (tensorPure polynomial 2 1 (monomial 1) + tensorPure polynomial 2 2 (monomial 2))) =
      tensorPure polynomial 2 1 (monomial 1) := by
    funext b
    rw [positiveTensorInclusion_positiveTensorProjection]
    fin_cases b <;> rfl
  rw [h]
  exact mixedSquare

end HigherToposTheory.WielandUnstableSquares
