module

public import HigherToposTheory.Chapter7.WielandOpSubmodule

/-!
# Degree-zero four-output operations as natural chain maps

The target degree of a raw operation at degree zero is written as `0 + i`.
Transport to `i` lets us use the chain map and naturality equations directly.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
namespace HigherToposTheory.WielandTower.FourOp

/-- Evaluate a degree-zero operation on the normalized chains of a simplex. -/
noncomputable def atZero (z : Obj 0) (m : SimplexCategory) : K.obj m ⟶ T m :=
  ChainComplex.ofHom (fun i => z.val m i ≫ ((T m).XIsoOfEq (Nat.zero_add i)).hom) fun i => by
    simpa only [Category.assoc, HomologicalComplex.d_comp_XIsoOfEq_hom,
      HomologicalComplex.XIsoOfEq_hom_comp_d] using
      congrArg (· ≫ ((T m).XIsoOfEq (Nat.zero_add i)).hom) (z.property.2 rfl m i)

/-- Evaluation commutes with every map of simplices on all four outputs. -/
theorem atZero_natural (z : Obj 0) {m l : SimplexCategory} (f : m ⟶ l) :
    K.map f ≫ atZero z l = atZero z m ≫ Tmap f := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f, atZero, ChainComplex.ofHom, Category.assoc]
  rw [← Category.assoc, z.property.1 f i, Category.assoc,
    HomologicalComplex.XIsoOfEq_hom_naturality]

end HigherToposTheory.WielandTower.FourOp
