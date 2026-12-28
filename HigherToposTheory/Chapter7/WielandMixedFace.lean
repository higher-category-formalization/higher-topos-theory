module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

/-- Every face except the first inner face of the mixed simplex
`(σ₀ x, σ₁ y)` has a coordinate degenerate over the zeroth face. -/
theorem mixed_face_zero {X Y : SSet.{0}} (n : ℕ)
    (hx : Subsingleton (X _⦋n⦌)) (hy : Subsingleton (Y _⦋n⦌))
    (x : X _⦋n + 1⦌) (y : Y _⦋n + 1⦌) (i : Fin (n + 3)) (hi : i ≠ 1) :
    (X.δ i (X.σ 0 x) = X.σ 0 (X.δ 0 x)) ∨
    (Y.δ i (Y.σ 1 y) = Y.σ 0 (Y.δ 0 y)) := by
  cases i using Fin.cases with
  | zero =>
    exact Or.inr ((Y.δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl y).trans
      (congrArg (Y.σ 0) (hy.elim _ _)))
  | succ i =>
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ k =>
      exact Or.inl ((X.δ_comp_σ_of_gt_apply (j := 0) (Fin.succ_pos k) x).trans
        (congrArg (X.σ 0) (hx.elim _ _)))

end HigherToposTheory.WielandTower
