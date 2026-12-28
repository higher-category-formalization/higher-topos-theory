module

public import HigherToposTheory.Chapter7.WielandSwapBase

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Swap

open HomologicalComplex BraidedCategory

private theorem onPair_map {A B C D : Target} (f : A ⟶ C) (g : B ⟶ D)
    (i j n : ℕ) (h : i + j = n) :
    ιTensorObj A B i j n h ≫ (f ⊗ₘ g).f n =
      (f.f i ⊗ₘ g.f j) ≫ ιTensorObj C D i j n h := by
  rw [tensorHom_def (f.f i) (g.f j), Category.assoc]
  exact ι_mapBifunctorMap f g F c i j n h

/-- Interchanging the two chain factors is natural in both chain maps. -/
theorem natural {A B C D : Target} (f : A ⟶ C) (g : B ⟶ D) :
    (f ⊗ₘ g) ≫ braid C D = braid A B ≫ (g ⊗ₘ f) := by
  refine HomologicalComplex.Hom.ext <| funext fun n => ?_
  refine mapBifunctor.hom_ext (K₁ := A) (K₂ := B) (F := F) (c := c) fun i j h => ?_
  change ιTensorObj A B i j n h ≫ (f ⊗ₘ g).f n ≫ (braid C D).f n =
    ιTensorObj A B i j n h ≫ (braid A B).f n ≫ (g ⊗ₘ f).f n
  rw [← Category.assoc, onPair_map, Category.assoc, onPair, ← Category.assoc,
    braiding_naturality, Category.assoc, ← Category.assoc (ιTensorObj A B i j n h),
    onPair, Category.assoc, onPair_map]

end HigherToposTheory.WielandTower.FourOp.Swap
