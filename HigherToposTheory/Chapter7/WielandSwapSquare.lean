module

public import HigherToposTheory.Chapter7.WielandSwapBase

/-!
# Involutivity of the interchange of two chain factors
-/

@[expose] public section

open CategoryTheory MonoidalCategory HomologicalComplex

namespace HigherToposTheory.WielandTower.FourOp.Swap

/-- Interchanging the two factors twice fixes every tensor summand. -/
theorem square (A B : Target) : braid A B ≫ braid B A = 𝟙 (A ⊗ B) := by
  refine hom_ext _ _ fun n => mapBifunctor.hom_ext fun i j h => ?_
  change ιTensorObj A B i j n h ≫ (braid A B).f n ≫ (braid B A).f n =
    ιTensorObj A B i j n h ≫ 𝟙 _
  rw [← Category.assoc, onPair, Category.assoc, onPair, SymmetricCategory.symmetry_assoc,
    Category.comp_id]

/-- The tensor interchange is inverted by interchanging the factors in reverse order. -/
noncomputable def iso (A B : Target) : A ⊗ B ≅ B ⊗ A where
  hom := braid A B
  inv := braid B A
  hom_inv_id := square A B
  inv_hom_id := square B A

end HigherToposTheory.WielandTower.FourOp.Swap
