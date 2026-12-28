module

public import HigherToposTheory.Chapter7.WielandMixedNextData

/-!
# Realizing the mixed primitive as a normalized cochain
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace HigherToposTheory.WielandTower.MixedNext

open SimplicialEilenbergMacLane

/-- On a degenerate pair, the extra degeneracy in the first coordinate makes
that coordinate twice degenerate, so the primitive is normalized. -/
theorem exists_primitive_map {X Y : SSet.{0}} {k : ℕ} (F : MixedNext X Y k) :
    ∃ w : X ⊗ Y ⟶ cochains (ZMod 2) (k+2), ∀ (a : X _⦋k+2⦌) (b : Y _⦋k+2⦌),
      (ncEquiv _ (k+2) w).val (a, b) = F.primitive a b := by
  let φ : NC (X ⊗ Y) (k+2) :=
    ⟨fun p ↦ F.primitive p.1 p.2, by
      intro m p α hα
      rw [SimplexCategory.mono_iff_injective] at hα
      obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α hα
      change F.primitive (X.map (SimplexCategory.σ i ≫ β).op p.1)
        (Y.map (SimplexCategory.σ i ≫ β).op p.2) = 0
      rw [op_comp, Functor.map_comp_apply]
      exact F.left 0 i (X.map β.op p.1) _⟩
  refine ⟨(ncEquiv _ (k+2)).symm φ, fun a b ↦ ?_⟩
  rw [Equiv.apply_symm_apply]

end HigherToposTheory.WielandTower.MixedNext
