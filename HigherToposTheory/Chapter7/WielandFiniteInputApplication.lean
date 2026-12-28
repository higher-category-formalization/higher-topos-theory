module

public import HigherToposTheory.Chapter7.WielandFiniteInputGrades
public import HigherToposTheory.Chapter7.WielandFiniteInputDimension
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Finite pointed cohomology for the Wieland tower

For HTT Warning 7.2.2.31, a finite simplicial target supplies both bounds
on pointed mod-two cohomology required before shifting the tower input.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower.FiniteInput

/-- Pointed mod-two cohomology is finite in every degree, including degree zero,
and vanishes above a dimension bound. -/
theorem finite_bounded {X : SSet.{0}} [X.Finite] (x : X _⦋0⦌) :
    (∀ n, Finite (PointH x n)) ∧ ∃ D : ℕ, ∀ n, D < n → Subsingleton (PointH x n) := by
  obtain ⟨d, hd⟩ := X.hasDimensionLT_of_finite
  exact ⟨fun n ↦ finite_pointH x n, d.pred,
    fun n hn ↦ pointH_above x d n (Nat.le_of_pred_lt hn)⟩

end HigherToposTheory.WielandTower.FiniteInput
