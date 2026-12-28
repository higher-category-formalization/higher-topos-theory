module

public import HigherToposTheory.Chapter7.WielandModelBase

public section

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp

/-- A homotopy to an endomorphism supported in degree zero fills every positive cycle. -/
theorem fill_supported {A : Target} {f : A ⟶ A} (h : _root_.Homotopy (𝟙 A) f)
    (hf : Supported f) (n : ℕ) {V : ModuleCat.{0} (ZMod 2)}
    (z : V ⟶ A.X (n+1)) (hz : z ≫ A.d (n+1) n = 0) :
    ∃ y : V ⟶ A.X (n+2), y ≫ A.d (n+2) (n+1) = z := by
  refine ⟨z ≫ h.hom (n+1) (n+2), ?_⟩
  have e := h.comm (n+1)
  rw [dNext_eq h.hom (show (ComplexShape.down ℕ).Rel (n+1) n from rfl),
    prevD_eq h.hom (show (ComplexShape.down ℕ).Rel (n+2) (n+1) from rfl), hf n] at e
  simpa only [HomologicalComplex.id_f, Category.comp_id, add_zero, Preadditive.comp_add,
    ← Category.assoc, hz, zero_comp, zero_add] using
    congrArg (z ≫ ·) e.symm

end HigherToposTheory.WielandTower.FourOp
