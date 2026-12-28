module

public import HigherToposTheory.Chapter7.WielandBinarySeparation
@[expose] public section

/-!
# Lower one output degree in a tensor of shifted maps
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis Swap
noncomputable section
variable {X Y : Target} {s t d e p q : ℕ}
variable {n : ℕ} (f : ∀ i, X.X i ⟶ Y.X (i+s)) (g : ∀ j, X.X j ⟶ Y.X (j+t))

section
variable (df : ∀ k a, k+s=a+1 → (X.X k ⟶ Y.X a))
def tensorLowerLeft (h : n+(s+t)=d+1) : (X ⊗ X).X n ⟶ (Y ⊗ Y).X d :=
  mapBifunctorDesc (K₁ := X) (K₂ := X) (F := F) (c := c) (j := n)
    fun i j b => if hi : 0 < i+s then
      (df i _ (by omega) ⊗ₘ g j) ≫ ιTensorObj Y Y (i+s-1) (j+t) d
        (by change i+j = n at b; omega)
    else 0

theorem tensorLowerLeft_joinCut (h : n+(s+t)=d+1)
    (i j : ℕ) (b : i+j=n) (x : X.X i) (y : X.X j) :
    tensorLowerLeft g df h (joinCut (X := X) b x y) =
      if hi : 0 < i+s then joinCut (X := Y) (p := i+s-1) (q := j+t) (by omega)
        (df i _ (by omega) x) (g j y) else 0 := by
  have r : ιTensorObj X X i j n b ≫ tensorLowerLeft g df h =
      if hi : 0 < i+s then (df i _ (by omega) ⊗ₘ g j) ≫
        ιTensorObj Y Y (i+s-1) (j+t) d (by omega) else 0 := by
    unfold tensorLowerLeft
    apply ι_mapBifunctorDesc
  unfold joinCut
  rw [← ModuleCat.comp_apply, r]
  split
  · rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  · rfl
end

section
variable (dg : ∀ k a, k+t=a+1 → (X.X k ⟶ Y.X a))
def tensorLowerRight (h : n+(s+t)=d+1) : (X ⊗ X).X n ⟶ (Y ⊗ Y).X d :=
  mapBifunctorDesc (K₁ := X) (K₂ := X) (F := F) (c := c) (j := n)
    fun i j b => if hi : 0 < j+t then
      (f i ⊗ₘ dg j _ (by omega)) ≫ ιTensorObj Y Y (i+s) (j+t-1) d
        (by change i+j = n at b; omega)
    else 0

theorem tensorLowerRight_joinCut (h : n+(s+t)=d+1)
    (i j : ℕ) (b : i+j=n) (x : X.X i) (y : X.X j) :
    tensorLowerRight f dg h (joinCut (X := X) b x y) =
      if hi : 0 < j+t then joinCut (X := Y) (p := i+s) (q := j+t-1) (by omega)
        (f i x) (dg j _ (by omega) y) else 0 := by
  have r : ιTensorObj X X i j n b ≫ tensorLowerRight f dg h =
      if hi : 0 < j+t then (f i ⊗ₘ dg j _ (by omega)) ≫
        ιTensorObj Y Y (i+s) (j+t-1) d (by omega) else 0 := by
    unfold tensorLowerRight
    apply ι_mapBifunctorDesc
  unfold joinCut
  rw [← ModuleCat.comp_apply, r]
  split
  · rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  · rfl
end
end
end HigherToposTheory.WielandTower.FourOp.Specialize
