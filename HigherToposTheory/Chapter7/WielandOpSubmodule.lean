module

public import HigherToposTheory.Chapter7.WielandOpBase

/-!
# Natural four-output operations

In degree zero we impose compatibility with the differential as well as naturality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

noncomputable section

/-- Natural families raising degree by `k`, restricted to chain maps in degree zero. -/
def ops (k : ℕ) : Submodule (ZMod 2) (Raw k) where
  carrier := {z | Natural z ∧ Closed z}
  zero_mem' := by
    constructor
    · intro m l f i
      simp
    · intro _ m i
      simp
  add_mem' := by
    rintro z w ⟨hz, cz⟩ ⟨hw, cw⟩
    constructor
    · intro m l f i
      simp only [Pi.add_apply, Preadditive.comp_add, Preadditive.add_comp, hz f i, hw f i]
    · intro h m i
      simp only [Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add, cz h m i, cw h m i]
  smul_mem' := by
    rintro a z ⟨hz, cz⟩
    constructor
    · intro m l f i
      simp only [Pi.smul_apply, Linear.comp_smul, Linear.smul_comp, hz f i]
    · intro h m i
      simp only [Pi.smul_apply, Linear.smul_comp, Linear.comp_smul, cz h m i]

/-- The degree-`k` object of the complex of four-output operations. -/
abbrev Obj (k : ℕ) := ModuleCat.of (ZMod 2) (ops k)

end

end HigherToposTheory.WielandTower.FourOp
