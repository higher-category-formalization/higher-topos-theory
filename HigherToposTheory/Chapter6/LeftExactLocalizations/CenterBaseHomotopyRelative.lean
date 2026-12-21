module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CospanCylinderGluing

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]
local notation "K" => Λ[2, 2]

private theorem cylinderEnd_natural_aux {A B : SSet.{u}} (f : A ⟶ B) (k : Fin 2) :
    f ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm k)) =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ (f ▷ I) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The grid comparison and the specified center-change map are homotopic
on the original two-leg cospan. The homotopy has stationary endpoints when
the bottom row is the prescribed degeneracy. -/
theorem exists_centerBaseHomotopy_relative {X : SSet.{u}}
    (P : (J : SSet.{u}) ⊗ J ⟶ X) (S : (K : SSet.{u}) ⊗ I ⟶ X)
    (B : (I : SSet.{u}) ⊗ I ⟶ X)
    (hB : (stdSimplex.δ (1 : Fin 3) ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ P = B)
    (hRow : SSet.ι₁ ≫ (J ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
      stdSimplex.σ (0 : Fin 2) ≫ SSet.ι₁ ≫ B)
    (hS₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ S =
      (leftCylinderEndpoint 1 I ▷ I) ≫ centerComparisonGridMap ≫ P)
    (hS₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ S = B) :
    ∃ H : ((K : SSet.{u}) ⊗ I) ⊗ I ⟶ X,
      SSet.ι₀ ≫ H = S ∧
      SSet.ι₁ ≫ H = (bookCospanInSquare ▷ I) ≫ centerComparisonGridMap ≫ P ∧
      (SSet.ι₀ ▷ I) ≫ H = fst (K : SSet.{u}) I ≫ SSet.ι₀ ≫ S ∧
      (SSet.ι₁ ▷ I) ≫ H = fst (K : SSet.{u}) I ≫ SSet.ι₁ ≫ S := by
  let F := fst (I ⊗ I) I ≫ (leftCylinderEndpoint 1 I ▷ I) ≫ centerComparisonGridMap ≫ P
  let G := centerUpperLegHomotopyMap ≫ P
  have hw : ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ F =
      ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ G := by
    dsimp only [F, G]
    simp only [← Category.assoc]
    rw [centerGridHomotopies_agree]
    simp only [Category.assoc]
  obtain ⟨H, hH₀, hH₁⟩ := exists_cospanDoubleCylinder F G hw
  have hEnd (k : Fin 2) (i : (I : SSet.{u}) ⟶ K) :
      (i ▷ I) ≫ lift (𝟙 ((K : SSet.{u}) ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) =
        lift (𝟙 ((I : SSet.{u}) ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
          ((i ▷ I) ▷ I) := cylinderEnd_natural_aux (i ▷ I) k
  have hEndTime₀ (i : (I : SSet.{u}) ⟶ K) :
      (i ▷ I) ≫ (SSet.ι₀ ▷ I) = (SSet.ι₀ ▷ I) ≫ ((i ▷ I) ▷ I) := by
    simpa only [MonoidalCategory.comp_whiskerRight] using
      congrArg (· ▷ (I : SSet.{u})) (SSet.ι₀_comp i).symm
  have hEndTime₁ (i : (I : SSet.{u}) ⟶ K) :
      (i ▷ I) ≫ (SSet.ι₁ ▷ I) = (SSet.ι₁ ▷ I) ≫ ((i ▷ I) ▷ I) := by
    simpa only [MonoidalCategory.comp_whiskerRight] using
      congrArg (· ▷ (I : SSet.{u})) (SSet.ι₁_comp i).symm
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · apply cospanCylinder_hom_ext
    · rw [← Category.assoc]
      change ((SSet.horn₂₂.ι₀₂ ▷ I) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ H = _
      rw [hEnd 0, Category.assoc, hH₀, hS₀]
      simp [F]
    · rw [← Category.assoc]
      change ((SSet.horn₂₂.ι₁₂ ▷ I) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ H = _
      rw [hEnd 0, Category.assoc, hH₁, hS₁]
      change SSet.ι₀ ≫ centerUpperLegHomotopyMap ≫ P = B
      rwa [← Category.assoc, centerUpperLegHomotopyMap_first]
  · apply cospanCylinder_hom_ext
    · rw [← Category.assoc]
      change ((SSet.horn₂₂.ι₀₂ ▷ I) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ H = _
      rw [hEnd 1, Category.assoc, hH₀,
        ← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_first]
      simp [F]
    · rw [← Category.assoc]
      change ((SSet.horn₂₂.ι₁₂ ▷ I) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) ≫ H = _
      rw [hEnd 1, Category.assoc, hH₁,
        ← MonoidalCategory.comp_whiskerRight_assoc, bookCospanInSquare_second]
      change SSet.ι₁ ≫ centerUpperLegHomotopyMap ≫ P = _
      rw [← Category.assoc, centerUpperLegHomotopyMap_last, Category.assoc]
  · apply cospanCylinder_hom_ext
    · rw [← Category.assoc, hEndTime₀, Category.assoc, hH₀,
        whiskerRight_fst_assoc SSet.horn₂₂.ι₀₂,
        ← SSet.ι₀_comp_assoc, hS₀]
      dsimp only [F]
      rw [whiskerRight_fst_assoc, SSet.ι₀_comp_assoc]
    · rw [← Category.assoc, hEndTime₀, Category.assoc, hH₁,
        whiskerRight_fst_assoc SSet.horn₂₂.ι₁₂,
        ← SSet.ι₀_comp_assoc, hS₁]
      dsimp only [G]
      rw [← Category.assoc, centerUpperLegHomotopyMap_time_zero]
      simp only [Category.assoc, hB]
  · apply cospanCylinder_hom_ext
    · rw [← Category.assoc, hEndTime₁, Category.assoc, hH₀,
        whiskerRight_fst_assoc SSet.horn₂₂.ι₀₂,
        ← SSet.ι₁_comp_assoc, hS₀]
      dsimp only [F]
      rw [whiskerRight_fst_assoc, SSet.ι₁_comp_assoc]
    · rw [← Category.assoc, hEndTime₁, Category.assoc, hH₁,
        whiskerRight_fst_assoc SSet.horn₂₂.ι₁₂,
        ← SSet.ι₁_comp_assoc, hS₁]
      dsimp only [G]
      rw [← Category.assoc, centerUpperLegHomotopyMap_time_one]
      simp only [Category.assoc]
      rw [hRow, ← Category.assoc leafComparisonLegClock,
        leafComparisonLegClock_collapse]

end HigherToposTheory
