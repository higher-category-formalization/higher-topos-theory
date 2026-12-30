module

public import HigherToposTheory.Chapter6.SlicePullbackComparison
public import HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Pullback pasting at factored legs and coproduct inclusions

These are the square comparisons in the coproduct and coequalizer arguments
of HTT Proposition 6.1.5.2 (April 2017, printed p. 564).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open scoped Simplicial

universe v

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- Factoring one leg of a supplied pullback square gives a triangle of
pullback squares, whose long edge is the original square. After applying a
functor, preservation of the first and last squares implies preservation of
the original square. -/
theorem exists_pullbackPasting_triangle {C : SSet.{v}}
    (hp : IsCartesianFibration (arrowEndpoint C 1)) (s : (Δ[2] : SSet.{v}) ⟶ C)
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (he : e ≫ arrowEndpoint C 1 = stdSimplex.δ 1 ≫ s)
    (hc : IsCartesianEdge (arrowEndpoint C 1) e) :
    ∃ t : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C,
      stdSimplex.δ 1 ≫ t = e ∧ t ≫ arrowEndpoint C 1 = s ∧
      IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 2 ≫ t) ∧
      IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 0 ≫ t) := by
  let p := arrowEndpoint C 1
  have hEnd : (stdSimplex.δ 0 ≫ e) ≫ p = stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ s := by
    rw [Category.assoc, he, ← Category.assoc, ← Category.assoc]
    congr 1
  obtain ⟨b, hbEnd, hbBase, hb⟩ := hp.2 (stdSimplex.δ 0 ≫ s) (stdSimplex.δ 0 ≫ e) hEnd
  obtain ⟨t, ht₁, ht₀, ht⟩ :=
    exists_triangle_of_cartesian_last hb hbEnd.symm s he.symm hbBase.symm
  have htLast : IsCartesianEdge p (stdSimplex.δ 0 ≫ t) := ht₀.symm ▸ hb
  exact ⟨t, ht₁, ht, (hp.isCartesianEdge_first_iff_long t htLast).2 (ht₁.symm ▸ hc), htLast⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pasting after applying the supplied functor uses the same triangle and
therefore preserves its whole original long square. -/
theorem isLimitDiagram_arrowCoherentSquare_of_pasting {C D : SSet.{v}} [D.Quasicategory]
    (hD : IsCartesianFibration (arrowEndpoint D 1)) (F : C ⟶ D)
    (t : (Δ[2] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (h₂ : IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ 2 ≫ t) ≫ F))
    (h₀ : IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ 0 ≫ t) ≫ F)) :
    IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ 1 ≫ t) ≫ F) := by
  let t' := t ≫ (ihom (Δ[1] : SSet.{v})).map F
  have hc (i : Fin 3) :
      IsCartesianEdge (arrowEndpoint D 1) (stdSimplex.δ i ≫ t') ↔
        IsLimitDiagram (arrowCoherentSquare (stdSimplex.δ i ≫ t) ≫ F) := by
    rw [isCartesianEdge_arrowTarget_iff_isLimitDiagram, ← Category.assoc, arrowCoherentSquare_ihom_map]
  exact (hc 1).1 ((hD.isCartesianEdge_first_iff_long t' ((hc 0).2 h₀)).1 ((hc 2).2 h₂))

open DisjointCoproductPullback

set_option backward.isDefEq.respectTransparency false in
/-- In the coproduct step of HTT 6.1.5.2, the pullback of the two original
summand inclusions stays a pullback under the same functor. The distinct-index
case uses preservation of the initial corner. The equal-index case uses
preservation of the original upper edge as an equivalence. -/
theorem isPullbackSquare_comp_of_coproductSummands {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {I : Type v}
    (F : C ⟶ D) (hInitF : ∀ x, LeanFormalizations.Quasicategories.IsInitial C x →
      LeanFormalizations.Quasicategories.IsInitial D (F.app (op ⦋0⦌) x))
    (hExistC : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hExistD : ∀ d : nerve (Discrete I) ⟶ D, ∃ c, IsInfinityColimit d c)
    (hInitC : HasInitialObject C) (hInitD : HasInitialObject D)
    (hPushC : AdmitsPushouts C) (hPushD : AdmitsPushouts D)
    (hUnivInitC : HasUniversalColimitsOfShape (⊥_ SSet.{v}) C)
    (hUnivInitD : HasUniversalColimitsOfShape (⊥_ SSet.{v}) D)
    (hUnivC : HasUniversalColimitsOfShape (nerve (Discrete I)) C)
    (hUnivD : HasUniversalColimitsOfShape (nerve (Discrete I)) D)
    (hDisC : HasDisjointCoproducts C) (hDisD : HasDisjointCoproducts D)
    (q : simplicialRightCone (nerve (Discrete I)) ⟶ C)
    (hq : IsColimitDiagram q) (hqF : IsColimitDiagram (q ≫ F)) (i j : I)
    (σ : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) (hσ : IsPullbackSquare σ)
    (hRight : rightSide ≫ σ = summand q i) (hBottom : bottomSide ≫ σ = summand q j) :
    IsPullbackSquare (σ ≫ F) := by
  have hRightF : rightSide ≫ σ ≫ F = summand (q ≫ F) i := by
    rw [summand_comp, ← Category.assoc, hRight]
  have hBottomF : bottomSide ≫ σ ≫ F = summand (q ≫ F) j := by
    rw [summand_comp, ← Category.assoc, hBottom]
  have hC := coproduct_square_isPullback_iff hExistC hInitC hPushC hUnivInitC hUnivC
    hDisC q hq i j σ hRight hBottom
  have hD := coproduct_square_isPullback_iff hExistD hInitD hPushD hUnivInitD hUnivD
    hDisD (q ≫ F) hqF i j (σ ≫ F) hRightF hBottomF
  by_cases h : i = j
  · apply (hD.2 h).2
    have hIso : IsEquivalenceEdge (upperSide ≫ σ) := (hC.2 h).1 hσ
    let e := SSet.Edge.mk' (SSet.yonedaEquiv (upperSide ≫ σ))
    have : IsIso (HomotopyCategory.homMk e) := hIso
    have hMap : IsIso (HomotopyCategory.homMk (e.map F)) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory F).map_isIso _
    change IsIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (upperSide ≫ σ ≫ F))))
    have he : (e.map F).edge = SSet.yonedaEquiv (upperSide ≫ σ ≫ F) := by
      rw [← Category.assoc]
      exact (SSet.yonedaEquiv_comp _ _).symm
    exact isIso_homMk_of_edge_eq _ _ (he.trans (SSet.Edge.mk'_edge _).symm) hMap
  · apply (hD.1 h).2
    have hCorner : upperLeftCorner (σ ≫ F) = F.app (op ⦋0⦌) (upperLeftCorner σ) := by
      rw [upperLeftCorner, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    rw [hCorner]
    exact hInitF _ ((hC.1 h).1 hσ)

end HigherToposTheory
