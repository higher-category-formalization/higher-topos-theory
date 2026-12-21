module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.StageAssembly
import all HigherToposTheory.Chapter6.LeftExactLocalizations.StageAssembly
import all HigherToposTheory.Chapter6.LeftExactLocalizations.PullbackComparisonFactors

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open Chapter5.ArrowLimits

/-- Compose the actual comparisons over the prescribed four-stage diagram
when each of their evaluated apex edges is inverted. -/
theorem exists_inverted_long_coneComparison_of_inverted_stages
    {K X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {L : X ⟶ Y}
    (P : (Δ[3] : SSet.{u}) ⟶ (ihom K).obj X)
    (F G H : (Δ[1] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X)
    (hFG : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G)
    (hGH : stdSimplex.δ (0 : Fin 2) ≫ G = stdSimplex.δ (1 : Fin 2) ≫ H)
    (hF : F ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P)
    (hG : G ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ P)
    (hH : H ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X =
      stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ P)
    (a : (sJoin (Δ[0] : SSet.{u}) K) _⦋0⦌)
    (hApexF : F ≫ evalAtVertex a X ∈ invertedArrows L)
    (hApexG : G ≫ evalAtVertex a X ∈ invertedArrows L)
    (hApexH : H ≫ evalAtVertex a X ∈ invertedArrows L) :
    ∃ W : (Δ[1] : SSet.{u}) ⟶ (ihom (sJoin (Δ[0] : SSet.{u}) K)).obj X,
      W ≫ (pre (sJoinInr (Δ[0] : SSet.{u}) K)).app X = cospanStageLongEdge ≫ P ∧
      stdSimplex.δ (1 : Fin 2) ≫ W = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ W = stdSimplex.δ (0 : Fin 2) ≫ H ∧
      comparisonArrowAt (transposeComparison W) a ∈ invertedArrows L := by
  obtain ⟨T₁, T₂, hFirst, hSecond, hPair, hThird, hLong⟩ :=
    exists_coneComparison_composite_three P F G H hFG hGH hF hG hH
  let W := stdSimplex.δ (1 : Fin 3) ≫ T₂
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j
    rfl
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j
    fin_cases j
    rfl
  refine ⟨W, by simpa only [W, cospanStageLongEdge, Category.assoc] using hLong, ?_, ?_, ?_⟩
  · dsimp only [W]
    rw [← Category.assoc, h₀, Category.assoc, hPair, ← Category.assoc, h₀,
      Category.assoc, hFirst]
  · dsimp only [W]
    rw [← Category.assoc, h₁, Category.assoc, hThird]
  · rw [transposeComparison_at]
    change stdSimplex.δ (1 : Fin 3) ≫ (T₂ ≫ evalAtVertex a X) ∈ invertedArrows L
    have hFirst' : stdSimplex.δ (2 : Fin 3) ≫ (T₁ ≫ evalAtVertex a X) ∈ invertedArrows L := by
      rwa [← Category.assoc, hFirst]
    have hSecond' : stdSimplex.δ (0 : Fin 3) ≫ (T₁ ≫ evalAtVertex a X) ∈ invertedArrows L := by
      rwa [← Category.assoc, hSecond]
    have hPair' : stdSimplex.δ (2 : Fin 3) ≫ (T₂ ≫ evalAtVertex a X) ∈ invertedArrows L := by
      simpa only [← Category.assoc, hPair] using
        inverted_long_of_triangle L (T₁ ≫ evalAtVertex a X) hFirst' hSecond'
    have hThird' : stdSimplex.δ (0 : Fin 3) ≫ (T₂ ≫ evalAtVertex a X) ∈ invertedArrows L := by
      rwa [← Category.assoc, hThird]
    exact inverted_long_of_triangle L (T₂ ≫ evalAtVertex a X) hPair' hThird'

end HigherToposTheory
