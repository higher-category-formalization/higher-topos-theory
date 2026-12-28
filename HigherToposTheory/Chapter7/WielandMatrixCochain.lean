module

public import HigherToposTheory.Chapter7.WielandPairSymmetry

/-!
# Normalized cochains from symmetric matrices

For the matrix test in HTT Warning 7.2.2.31, a symmetric matrix prescribes
values on codimension-two faces. Only the subsequent cocycle condition
requires a constraint on the row sums.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Extend the deleted rows by zero off the double cofaces. -/
theorem matrix_cochain {n : ℕ} (G : Fin (n + 3) → Fin (n + 3) → ZMod 2)
    (hsym : ∀ i j, G i j = G j i) :
    ∃ c : (⦋n⦌ ⟶ ⦋n + 2⦌) → ZMod 2, IsNormalized (ZMod 2) c ∧
      ∀ (i : Fin (n + 3)) (j : Fin (n + 2)),
        c (SimplexCategory.δ j ≫ SimplexCategory.δ i) = deletedRow G i j := by
  let face : Fin (n + 3) × Fin (n + 2) → (⦋n⦌ ⟶ ⦋n + 2⦌) :=
    fun p => SimplexCategory.δ p.2 ≫ SimplexCategory.δ p.1
  let value := Function.uncurry (deletedRow G)
  have hv : value.FactorsThrough face := by
    intro p q h
    exact pair_value G hsym p.1 q.1 p.2 q.2 h
  refine ⟨Function.extend face value 0, ?_, fun i j => hv.extend_apply 0 (i, j)⟩
  intro α hα
  refine Function.extend_apply' (f := face) value 0 α ?_
  rintro ⟨p, rfl⟩
  apply hα
  unfold face
  infer_instance

end HigherToposTheory.WielandTower
