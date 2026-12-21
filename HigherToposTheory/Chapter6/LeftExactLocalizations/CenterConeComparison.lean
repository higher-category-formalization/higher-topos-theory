module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterBaseHomotopyRelative
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ConeComparisonBoundaryTransport
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ExactCospanPullback
public import HigherToposTheory.Chapter6.LeftExactLocalizations.VerticalPullbackPrism
import all HigherToposTheory.Chapter4.LimitConeMorphisms
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]
local notation "K" => Λ[2, 2]

private theorem terminalFaces : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ.{u} (1 : Fin 3) =
    stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Change the center of the original cospan, retaining the supplied cones
and both leg transformations. Its apex comparison is inverted by pullback
stability if the shared center edge is inverted. -/
theorem exists_inverted_centerConeComparison {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {L : X ⟶ Y} (hS : IsPullbackStableArrowClass (invertedArrows L))
    (hX : ∀ p : (K : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (A C : (J : SSet.{u}) ⟶ X)
    (S : (K : SSet.{u}) ⊗ I ⟶ X)
    (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hA₂ : stdSimplex.δ (2 : Fin 3) ≫ A = leftCylinderEndpoint 1 I ≫ O)
    (hA₁ : stdSimplex.δ (1 : Fin 3) ≫ A = leftCylinderEndpoint 1 I ≫ R)
    (hC₂ : stdSimplex.δ (2 : Fin 3) ≫ C = SSet.ι₁ ≫ O)
    (hC₁ : stdSimplex.δ (1 : Fin 3) ≫ C = SSet.ι₁ ≫ R)
    (hAC : stdSimplex.δ (0 : Fin 3) ≫ A = stdSimplex.δ (0 : Fin 3) ≫ C)
    (hCenter : stdSimplex.δ (0 : Fin 3) ≫ A ∈ invertedArrows L)
    (hS₀ : (SSet.horn₂₂.ι₀₂ ▷ I) ≫ S = centerLegTriangleMap ≫ A)
    (hS₁ : (SSet.horn₂₂.ι₁₂ ▷ I) ≫ S = centerLegTriangleMap ≫ C) :
    ∃ F : (I : SSet.{u}) ⟶ (ihom (simplicialJoin (Δ[0] : SSet.{u}) K)).obj X,
      F ≫ (pre (simplicialJoinInr (Δ[0] : SSet.{u}) K)).app X = curry S ∧
      stdSimplex.δ (1 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ O) ∧
      stdSimplex.δ (0 : Fin 2) ≫ F = functionSpaceDiagramPoint (horn22LeftConeIsoSquare.hom ≫ R) ∧
      F ≫ evalAtVertex (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)) X ∈ invertedArrows L := by
  have hTerm : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ C =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ A := by
    rw [← Category.assoc, terminalFaces, Category.assoc, ← hAC]
  obtain ⟨W, hW, hWRow, hWCol⟩ := exists_pullbackSquare_two_legs hX
    (stdSimplex.δ (1 : Fin 3) ≫ C) (stdSimplex.δ (0 : Fin 3) ≫ A) hTerm
  obtain ⟨Q, hQ₀, hQ₁, hQCol, hQ₂⟩ :=
    exists_verticalPullbackPrism_of_triangle R W A hR hW (hC₁.symm.trans hWRow.symm)
      hWCol.symm hA₁
  let B := centerLegTriangleMap ≫ C
  have hB₀ : SSet.ι₀ ≫ B = SSet.ι₁ ≫ O := by
    dsimp only [B]
    rw [← Category.assoc, centerLegTriangleMap_first, hC₂]
  have hB₁ : SSet.ι₁ ≫ B = stdSimplex.δ (1 : Fin 3) ≫ C := by
    dsimp only [B]
    rw [← Category.assoc, centerLegTriangleMap_last]
  have hBc : leftCylinderEndpoint 1 I ≫ B = stdSimplex.δ (0 : Fin 3) ≫ A := by
    dsimp only [B]
    rw [← Category.assoc, centerLegTriangleMap_center, ← hAC]
  have hBl : leftCylinderEndpoint 0 I ≫ B ∈ invertedArrows L := by
    dsimp only [B]
    rw [← Category.assoc, centerLegTriangleMap_leaf, SSet.const_comp]
    exact inverted_const L _
  have hQedge (k : Fin 3) : leftCylinderEndpoint 1 I ≫ (I ◁ stdSimplex.δ k) ≫ Q =
      stdSimplex.δ k ≫ A := by
    rw [← Category.assoc, Chapter5.ArrowLimits.leftCylinderEndpoint_naturality,
      Category.assoc, hQCol]
  obtain ⟨P, hP₀, hP₁, hPB, hPRow, hPQ, hPInv⟩ :=
    exists_inverted_centerGridComparison hS O R B Q hO hQ₂ (hQ₀.symm ▸ hW) hQ₁
      hB₀.symm (hA₂.symm.trans (hQedge 2).symm) (hBc.trans (hQedge 0).symm)
      (by rw [hQ₀, hWRow, hB₁]) (hBc.symm ▸ hCenter) hBl
  have hPCol : centerGridLastColumn ≫ P = A := by
    rw [← centerComparisonGridMap_rightBoundary, Category.assoc, hPQ, hQCol]
  obtain ⟨H, hH₀, hH₁, hh₀, hh₁⟩ := exists_centerBaseHomotopy_relative P S B hPB hPRow
    (by rw [hS₀, ← Category.assoc, centerComparisonGridMap_rightLeg, Category.assoc, hPCol]) hS₁
  let chart := horn22LeftConeIsoSquare.{u}.hom
  let F := (chart ▷ I) ≫ centerComparisonGridMap ≫ P
  let i := simplicialJoinInr (Δ[0] : SSet.{u}) K
  have hFBase : (i ▷ I) ≫ F = (bookCospanInSquare ▷ I) ≫ centerComparisonGridMap ≫ P := by
    dsimp only [F]
    rw [← MonoidalCategory.comp_whiskerRight_assoc]
    rfl
  let a := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K)
  have ha : chart.app _ a = leafComparisonApex := by
    dsimp only [a, chart]
    have he := bookCospanApexInSquare.{u}
    change simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ horn22LeftConeIsoSquare.hom = _ at he
    rw [← SSet.yonedaEquiv_comp, he, Equiv.apply_symm_apply]
  have haChart : lift (SSet.const a) (𝟙 (I : SSet.{u})) ≫ (chart ▷ I) =
      IntervalCorrespondence.intervalEdge leafComparisonApex := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [IntervalCorrespondence.intervalEdge, Category.assoc, whiskerRight_fst,
        lift_fst_assoc, lift_fst, SSet.const_comp, ha]
    · simp [IntervalCorrespondence.intervalEdge]
  have hFInv : curry F ≫ evalAtVertex a X ∈ invertedArrows L := by
    rw [comp_evalAtVertex, uncurry_curry]
    dsimp only [F]
    rwa [← Category.assoc, haChart]
  have hH₁' : SSet.ι₁ ≫ H = (i ▷ I) ≫ F := hH₁.trans hFBase.symm
  let : Mono i := LeanFormalizations.Quasicategories.mono_inr _ _
  obtain ⟨G, hG, hG₀, hG₁, hGI⟩ :=
    exists_inverted_coneComparison_over_baseHomotopy i L a F H S hH₀ hH₁' hh₀ hh₁ hFInv
  refine ⟨G, hG, ?_, ?_, hGI⟩
  · rw [hG₀, ← endpoint_zero, endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₀ ≫ F) = _
    dsimp only [F]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, hP₀]
  · rw [hG₁, ← endpoint_one, endpoint_curry]
    change functionSpaceDiagramPoint (SSet.ι₁ ≫ F) = _
    dsimp only [F]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, hP₁]

end HigherToposTheory
