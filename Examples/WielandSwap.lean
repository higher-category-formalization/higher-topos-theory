module

import HigherToposTheory.Chapter7.WielandSwapElement

/-!
# Interchange moves a pure tensor

On the plane over the field of two elements concentrated in degree zero,
the coefficient of `e₁ ⊗ e₂` drops from one to zero under interchange.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet HomologicalComplex
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Swap

noncomputable section

private abbrev plane : Target :=
  (ChainComplex.single₀ V).obj (ModuleCat.of (ZMod 2) (ZMod 2 × ZMod 2))

private abbrev e₁ : plane.X 0 := (1, 0)
private abbrev e₂ : plane.X 0 := (0, 1)
private abbrev inc := ιTensorObj plane plane 0 0 0 rfl

private theorem braid_moves_tensor :
    (braid plane plane).f 0 (inc (e₁ ⊗ₜ[ZMod 2] e₂)) ≠ inc (e₁ ⊗ₜ[ZMod 2] e₂) := by
  rw [braid_tmul plane plane (i := 0) (j := 0) rfl e₁ e₂]
  -- Project onto the first coordinate on the left and the second on the right.
  let coord := (TensorProduct.lid (ZMod 2) (ZMod 2)).toLinearMap.comp
    (TensorProduct.map (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2))
      (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2)))
  let proj : ∀ i j : ℕ, i + j = 0 → (plane.X i ⊗ plane.X j ⟶ ModuleCat.of (ZMod 2) (ZMod 2))
    | 0, 0, _ => ModuleCat.ofHom coord
    | _, _, _ => 0
  let detect := mapBifunctorDesc (K₁ := plane) (K₂ := plane) (F := F) (c := c) (j := 0) proj
  have eq : inc ≫ detect = ModuleCat.ofHom coord :=
    ι_mapBifunctorDesc (K₁ := plane) (K₂ := plane) (F := F) (c := c) (j := 0) proj 0 0 rfl
  intro h
  have he := congrArg detect h
  change (inc ≫ detect) (e₂ ⊗ₜ[ZMod 2] e₁) = (inc ≫ detect) (e₁ ⊗ₜ[ZMod 2] e₂) at he
  rw [eq] at he
  change coord (e₂ ⊗ₜ[ZMod 2] e₁) = coord (e₁ ⊗ₜ[ZMod 2] e₂) at he
  simp [coord, e₁, e₂] at he

end

end HigherToposTheory.WielandTower.FourOp.Swap
