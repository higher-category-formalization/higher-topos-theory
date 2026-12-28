module

public import HigherToposTheory.Chapter7.WielandOpBase

/-! # Naturality of the differential on four-output operations -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

variable {k : ℕ}

/-- The differential preserves naturality in the standard simplex. -/
theorem bd_natural {z : Raw (k+1)} (h : Natural z) : Natural (bd z) := by
  intro m l f i
  unfold bd
  rw [Preadditive.comp_add, Preadditive.add_comp]
  apply congrArg₂ (· + ·)
  · rw [← Category.assoc, h f i, Category.assoc, (Tmap f).comm, Category.assoc]
  · cases i with
    | zero => simp only [lower, comp_zero, zero_comp]
    | succ i =>
      simp only [lower, (K.map f).comm_assoc, Category.assoc]
      rw [← Category.assoc ((K.map f).f i), h f i, Category.assoc,
        HomologicalComplex.XIsoOfEq_hom_naturality]

end HigherToposTheory.WielandTower.FourOp
