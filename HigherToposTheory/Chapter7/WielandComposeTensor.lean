module

public import HigherToposTheory.Chapter7.WielandBinarySeparation

/-!
# Tensor two maps that raise degree
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis Swap
noncomputable section
variable {X Y : Target} {s t d e p q : ℕ}
variable (f : ∀ i, X.X i ⟶ Y.X (i+s)) (g : ∀ j, X.X j ⟶ Y.X (j+t))

def tensorRaise (a : d+(s+t) = e) : (X ⊗ X).X d ⟶ (Y ⊗ Y).X e :=
  mapBifunctorDesc (K₁ := X) (K₂ := X) (F := F) (c := c) (j := d)
    fun i j h => (f i ⊗ₘ g j) ≫ ιTensorObj Y Y (i+s) (j+t) e
      (by change i+j = d at h; omega)

theorem incl_tensorRaise (a : d+(s+t) = e) (h : p+q = d) :
    ιTensorObj X X p q d h ≫ tensorRaise f g a =
      (f p ⊗ₘ g q) ≫ ιTensorObj Y Y (p+s) (q+t) e (by omega) := by
  unfold tensorRaise
  apply ι_mapBifunctorDesc

theorem tensorRaise_joinCut (a : d+(s+t) = e) (h : p+q = d) (u : X.X p) (v : X.X q) :
    tensorRaise f g a (joinCut (X := X) h u v) =
      joinCut (X := Y) (p := p+s) (q := q+t) (by omega) (f p u) (g q v) := by
  have r := ConcreteCategory.congr_hom (incl_tensorRaise f g a h) (u ⊗ₜ[ZMod 2] v)
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul] at r
  exact r

end
end HigherToposTheory.WielandTower.FourOp.Specialize
