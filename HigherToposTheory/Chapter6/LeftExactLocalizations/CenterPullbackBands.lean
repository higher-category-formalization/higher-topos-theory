module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.RelativePrismComposition
public import HigherToposTheory.Chapter6.LeftExactLocalizations.PrismVertexCoordinates

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

private theorem firstRow_prismFace (k : Fin 3) :
    stdSimplex.δ.{u} k ≫ SSet.ι₀ = SSet.ι₀ ≫ (stdSimplex.δ k ▷ I) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]

private theorem adjacentPrismRows :
    (SSet.ι₀ : (I : SSet.{u}) ⟶ I ⊗ I) ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) =
      SSet.ι₁ ≫ (I ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp only [Category.assoc, whiskerLeft_snd, SSet.ι₀_snd_assoc, SSet.ι₁_snd_assoc]
    exact const_middleVertex_eq I

private theorem topRow_right_of_rightFace {X : SSet.{u}}
    (V : (J : SSet.{u}) ⊗ I ⟶ X) (Q : (I : SSet.{u}) ⊗ J ⟶ X)
    (hV : rightSquareInclusion ≫ V = (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q) :
    stdSimplex.δ (0 : Fin 3) ≫ SSet.ι₀ ≫ V =
      SSet.ι₁ ≫ (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q := by
  calc
    _ = SSet.ι₀ ≫ rightSquareInclusion ≫ V := by
      rw [← Category.assoc, firstRow_prismFace, Category.assoc]
      rfl
    _ = SSet.ι₀ ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q := congrArg (SSet.ι₀ ≫ ·) hV
    _ = _ := by rw [← Category.assoc, adjacentPrismRows, Category.assoc]

private theorem topRow_outer_of_outerFace {X : SSet.{u}}
    (V : (J : SSet.{u}) ⊗ I ⟶ X) (B O : (I : SSet.{u}) ⊗ I ⟶ X)
    (hV : outerSquareInclusion ≫ V = B) (hw : SSet.ι₁ ≫ O = SSet.ι₀ ≫ B) :
    stdSimplex.δ (1 : Fin 3) ≫ SSet.ι₀ ≫ V = SSet.ι₁ ≫ O := by
  calc
    _ = SSet.ι₀ ≫ outerSquareInclusion ≫ V := by
      rw [← Category.assoc, firstRow_prismFace, Category.assoc]
      rfl
    _ = SSet.ι₀ ≫ B := congrArg (SSet.ι₀ ≫ ·) hV
    _ = _ := hw.symm

/-- Complete the two rows of a pullback grid over a supplied right-hand
prism. The upper left square compares the two supplied limits. The lower
band determines its right column. -/
theorem exists_pullbackBands_of_rightPrism {X : SSet.{u}} [X.Quasicategory]
    (O B : (I : SSet.{u}) ⊗ I ⟶ X) (Q : (I : SSet.{u}) ⊗ J ⟶ X)
    (T : (J : SSet.{u}) ⟶ X)
    (hTop : IsPullbackSquare O)
    (hR₂ : IsPullbackSquare ((I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q))
    (hR₀ : IsPullbackSquare ((I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q))
    (hw : SSet.ι₁ ≫ O = SSet.ι₀ ≫ B)
    (hc₂ : leftCylinderEndpoint 1 I ≫ O =
      leftCylinderEndpoint 1 I ≫ (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q)
    (hc₀ : leftCylinderEndpoint 1 I ≫ B =
      leftCylinderEndpoint 1 I ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q)
    (hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T =
      SSet.ι₁ ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q)
    (hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ B) :
    ∃ U V : (J : SSet.{u}) ⊗ I ⟶ X,
      outerSquareInclusion ≫ U = O ∧ outerSquareInclusion ≫ V = B ∧
      rightSquareInclusion ≫ U = (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q ∧
      rightSquareInclusion ≫ V = (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q ∧
      SSet.ι₁ ≫ V = T ∧ SSet.ι₁ ≫ U = SSet.ι₀ ≫ V ∧
      IsPullbackSquare (leftSquareInclusion ≫ U) := by
  obtain ⟨V, hVR, hVO, hVT, _⟩ :=
    exists_pullbackPrism_of_triangle B ((I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q) T hR₀ hc₀
      (by simpa only [Category.assoc] using hT₀) hT₁
  obtain ⟨U, hUR, hUO, hUT, hUL⟩ :=
    exists_pullbackPrism_of_triangle O ((I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q)
      (SSet.ι₀ ≫ V) hR₂ hc₂ (topRow_right_of_rightFace V Q hVR)
      (topRow_outer_of_outerFace V B O hVO hw)
  refine ⟨U, V, hUO, hVO, hUR, hVR, hVT, hUT, ?_⟩
  exact hUL.2 hTop

end HigherToposTheory
