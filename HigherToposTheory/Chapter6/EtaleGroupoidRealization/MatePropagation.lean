module
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.SliceGraph
import all HigherToposTheory.Chapter6.SliceCounitSquares
open CategoryTheory MonoidalCategory Opposite SSet LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u
namespace HigherToposTheory.ShiftSection
open SliceClassification EtaleSliceFunctor EtaleTransition

/- HTT 6.3.5.13 (b″), p. 625. In the strict model of 6.3.5.8,
propagate the terminal comparison along the two pullback squares. -/
private theorem propagateMate {M Y : SSet.{u}} [M.Quasicategory] [Y.Quasicategory]
    {A B C : M ⟶ Y} (u₁ : SSet.Homotopy A B) (u₂ : SSet.Homotopy B C)
    (o : M _⦋0⦌) (ho : IsFinal M o)
    (h₁ : ∀ {a b : M _⦋0⦌} (e : Edge a b),
      IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ u₁.h))
    (h₂ : ∀ {a b : M _⦋0⦌} (e : Edge a b),
      IsPullbackSquare ((SSet.yonedaEquiv.symm e.edge ▷ Δ[1]) ≫ u₂.h))
    (h : IsIso (homMk (homEdge u₁ o) ≫
      homMk (homEdge u₂ o))) (x : M _⦋0⦌) :
    IsIso (homMk (homEdge u₁ x) ≫
      homMk (homEdge u₂ x)) := by
  obtain ⟨ht⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ho).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := exists_homMk_eq (ht.from (HomotopyCategory.mk x))
  exact isIso_top_of_adjacent_isPullbackSquare (isSquareWithSides_homotopy u₁ e)
    (isSquareWithSides_homotopy u₂ e) (h₁ e) (h₂ e) h
end HigherToposTheory.ShiftSection
