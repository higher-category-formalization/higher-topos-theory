module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# Collapsing a repeated vertex of a shuffle face

For HTT Warning 7.2.2.31, the surviving projection of a fixed shuffle face
is a map from the 3-simplex to the 2-simplex.
-/

open CategoryTheory Simplicial SimplexCategory

namespace HigherToposTheory.WielandTower.SquareProbe

/-- Collapse two adjacent vertices with the same image under `p`. -/
public theorem collapse (p : ⦋3⦌ ⟶ ⦋2⦌) :
    ∃ θ : ⦋3⦌ ⟶ ⦋3⦌, ¬ Function.Injective θ.toOrderHom ∧ θ ≫ p = p := by
  have small (f : ⦋3⦌ ⟶ ⦋2⦌) : ¬ Function.Injective f.toOrderHom := by
    rw [← SimplexCategory.mono_iff_injective]
    intro hf
    exact (by decide : ¬ 3 ≤ 2) (le_of_mono f)
  obtain ⟨i, q, rfl⟩ := eq_σ_comp_of_not_injective p (small p)
  refine ⟨σ i ≫ δ i.castSucc, ?_, ?_⟩
  · intro h
    exact small (σ i) (Function.Injective.of_comp (f := (δ i.castSucc).toOrderHom) h)
  · rw [Category.assoc, δ_comp_σ_self_assoc]

end HigherToposTheory.WielandTower.SquareProbe
