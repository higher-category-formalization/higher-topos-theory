module

public import HigherToposTheory.Chapter7.WielandOpBase

/-!
# Linearity of the differential on four-output operations
-/

@[expose] public section
open CategoryTheory SSet MonoidalCategory
namespace HigherToposTheory.WielandTower.FourOp

/-- The differential as a linear map before restricting to natural operations. -/
noncomputable def bdLinear (k : ℕ) : Raw (k+1) →ₗ[ZMod 2] Raw k where
  toFun := bd
  map_add' z w := by
    funext m i
    cases i <;> simp only [bd, lower, Pi.add_apply, Preadditive.add_comp,
      Preadditive.comp_add, add_zero, add_add_add_comm]
  map_smul' a z := by
    funext m i
    cases i <;> simp only [bd, lower, Pi.smul_apply, Linear.smul_comp, Linear.comp_smul,
      RingHom.id_apply, smul_add, smul_zero]

end HigherToposTheory.WielandTower.FourOp
