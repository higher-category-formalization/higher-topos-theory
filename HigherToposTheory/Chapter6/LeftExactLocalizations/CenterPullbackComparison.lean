module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackGrid
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterBandInversion
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates

public section

open CategoryTheory Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

/-- Construct the actual comparison of the two supplied cones from the
center-change grid. Its apex is inverted by pullback stability via the
section of (b ×_{Rb} c → c). -/
theorem exists_inverted_centerGridComparison {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} (hS : IsPullbackStableArrowClass (invertedArrows L))
    (O R B : (I : SSet.{u}) ⊗ I ⟶ X) (Q : (I : SSet.{u}) ⊗ J ⟶ X)
    (hTop : IsPullbackSquare O)
    (hR₂ : IsPullbackSquare ((I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q))
    (hR₀ : IsPullbackSquare ((I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q))
    (hRO : (I ◁ stdSimplex.δ (1 : Fin 3)) ≫ Q = R)
    (hw : SSet.ι₁ ≫ O = SSet.ι₀ ≫ B)
    (hc₂ : leftCylinderEndpoint 1 I ≫ O =
      leftCylinderEndpoint 1 I ≫ (I ◁ stdSimplex.δ (2 : Fin 3)) ≫ Q)
    (hc₀ : leftCylinderEndpoint 1 I ≫ B =
      leftCylinderEndpoint 1 I ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q)
    (hBottom : SSet.ι₁ ≫ B = SSet.ι₁ ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q)
    (hCenter : leftCylinderEndpoint 1 I ≫ B ∈ invertedArrows L)
    (hFixed : leftCylinderEndpoint 0 I ≫ B ∈ invertedArrows L) :
    ∃ P : (J : SSet.{u}) ⊗ J ⟶ X,
      SSet.ι₀ ≫ centerComparisonGridMap ≫ P = O ∧
      SSet.ι₁ ≫ centerComparisonGridMap ≫ P = R ∧
      (stdSimplex.δ (1 : Fin 3) ⊗ₘ stdSimplex.δ (0 : Fin 3)) ≫ P = B ∧
      SSet.ι₁ ≫ (J ◁ stdSimplex.δ (0 : Fin 3)) ≫ P =
        stdSimplex.σ (0 : Fin 2) ≫ SSet.ι₁ ≫ B ∧
      (stdSimplex.δ (0 : Fin 3) ▷ J) ≫ P = Q ∧
      IntervalCorrespondence.intervalEdge leafComparisonApex ≫
        centerComparisonGridMap ≫ P ∈ invertedArrows L := by
  let T := stdSimplex.σ (0 : Fin 2) ≫ SSet.ι₁ ≫ B
  have hT₀ : stdSimplex.δ (0 : Fin 3) ≫ T =
      SSet.ι₁ ≫ (I ◁ stdSimplex.δ (0 : Fin 3)) ≫ Q := by
    dsimp only [T]
    rw [← Category.assoc, stdSimplex_δ_zero_comp_σ_zero, Category.id_comp, hBottom]
  have hT₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ B := by
    dsimp only [T]
    rw [← Category.assoc, stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  obtain ⟨U, V, P, hUO, hVB, hP₂, hP₀, hPQ, hVT, hUV, hVQ, hUL⟩ :=
    exists_pullbackGrid_of_rightPrism O B Q T hTop hR₂ hR₀ hw hc₂ hc₀ hT₀ hT₁
  have hInv : SSet.ι₀ ≫ leftSquareInclusion ≫ U ∈ invertedArrows L :=
    inverted_apex_of_centerBands hS U V B hUV hUL (hVQ.symm ▸ hR₀) hVB hVT hCenter hFixed
  refine ⟨P, ?_, ?_, ?_, ?_, hPQ, ?_⟩
  · rw [← Category.assoc, centerComparisonGridMap_first, tensorHom_def, Category.assoc, hP₂]
    exact hUO
  · rw [← Category.assoc, centerComparisonGridMap_last, tensorHom_def',
      Category.assoc, hPQ, hRO]
  · rw [tensorHom_def, Category.assoc, hP₀]
    exact hVB
  · rwa [hP₀]
  · rw [← Category.assoc, centerComparisonGridMap_apex, Category.assoc, Category.assoc, hP₂]
    exact hInv

end HigherToposTheory
