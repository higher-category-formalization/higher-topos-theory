module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackBands

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

/-- Complete the two rows of a pullback grid over a supplied right-hand
prism. The upper left square compares the two supplied limits. The lower
band determines its right column. -/
theorem exists_pullbackGrid_of_rightPrism {X : SSet.{u}} [X.Quasicategory]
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
    ∃ (U V : (J : SSet.{u}) ⊗ I ⟶ X) (P : (J : SSet.{u}) ⊗ J ⟶ X),
      outerSquareInclusion ≫ U = O ∧ outerSquareInclusion ≫ V = B ∧
      (J ◁ stdSimplex.δ (2 : Fin 3)) ≫ P = U ∧
      (J ◁ stdSimplex.δ (0 : Fin 3)) ≫ P = V ∧
      (stdSimplex.δ (0 : Fin 3) ▷ J) ≫ P = Q ∧
      SSet.ι₁ ≫ V = T ∧ SSet.ι₁ ≫ U = SSet.ι₀ ≫ V ∧
      rightSquareInclusion ≫ V = (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q ∧
      IsPullbackSquare (leftSquareInclusion ≫ U) := by
  obtain ⟨U, V, hUO, hVO, hUR, hVR, hVT, hUT, hLeft⟩ :=
    exists_pullbackBands_of_rightPrism O B Q T hTop hR₂ hR₀ hw hc₂ hc₀ hT₀ hT₁
  have hRel₂ : (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q =
      (stdSimplex.δ (0 : Fin 3) ▷ I) ≫ U := hUR.symm
  have hRel₀ : (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q =
      (stdSimplex.δ (0 : Fin 3) ▷ I) ≫ V := hVR.symm
  have hFill := exists_cylinderTriangle_relative (A := (I : SSet.{u}))
    (B := (J : SSet.{u})) (C := X) (stdSimplex.δ (0 : Fin 3)) U V hUT Q hRel₂ hRel₀
  obtain ⟨P, hP₂, hP₀, hPQ⟩ := hFill
  refine ⟨U, V, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hUO
  · exact hVO
  · exact hP₂
  · exact hP₀
  · exact hPQ
  · exact hVT
  · exact hUT
  · exact hVR
  · exact hLeft

end HigherToposTheory
