module

public import HigherToposTheory.Chapter7.WielandModelBase

/-!
# Degree-zero fillers for a contracted model
-/

public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.FourOp

/-- A degree-zero family killed by the endpoint of a contraction bounds. -/
theorem fill_kernel {A : Target} {f : A ⟶ A} (h : _root_.Homotopy (𝟙 A) f)
    {V : ModuleCat.{0} (ZMod 2)} (z : V ⟶ A.X 0) (hz : z ≫ f.f 0 = 0) :
    ∃ y : V ⟶ A.X 1, y ≫ A.d 1 0 = z := by
  refine ⟨z ≫ h.hom 0 1, ?_⟩
  have e := h.comm 0
  rw [HomologicalComplex.id_f, Homotopy.dNext_zero_chainComplex, zero_add,
    Homotopy.prevD_chainComplex] at e
  simpa only [Category.comp_id, Preadditive.comp_add, hz, add_zero, Category.assoc] using
    (congrArg (z ≫ ·) e).symm

end HigherToposTheory.WielandTower.FourOp
