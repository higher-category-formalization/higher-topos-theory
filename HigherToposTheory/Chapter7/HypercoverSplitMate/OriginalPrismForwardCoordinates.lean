module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismUpperPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMatePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMatePrismUpperPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismEvaluatedIdentities
import all HigherToposTheory.Chapter7.HypercoverSplitMate.RefinementPrismEvaluatedPasting
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates

/-! The pasted prism equations have one literal coefficient point and
one pair of diagonal paths in the refined Kan target. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r) (p : (originalPrismSourceStage K b).obj _⦋0⦌)

include P W in
private theorem originalMiddlePrism_coefficientPoint :
    ((spacesHom (originalStageCoefficient M dM K b)).hom ≫
      (spacesHom (targetRefinement M dM K r)).hom).app (op ⦋0⦌) p =
      ((spacesHom (sourceStageRefinement K r)).hom ≫
        (spacesHom (originalStageCoefficient M dM K a)).hom).app (op ⦋0⦌) p := by
  obtain ⟨h₂, h₁⟩ := nativePrismSquareAt_shared (nativeOriginalMiddlePrism P r)
    W.middleSource W.middleTarget p
  obtain ⟨hP, _, hR⟩ := originalMiddlePrism_evaluatedIdentities P r W p
  have h₀ := edgeSource_eq_of_simplex_eq (originalMiddleSquare_lower P r W p)
  have h₁' := edgeSource_eq_of_simplex_eq (originalMiddleSquare_upper P r W p)
  exact h₀.symm.trans ((edgeTarget_eq_of_simplex_eq hP).trans
    ((edgeSource_eq_of_simplex_eq h₂).trans ((edgeSource_eq_of_simplex_eq h₁).trans
      ((edgeTarget_eq_of_simplex_eq hR).symm.trans h₁'))))

private abbrev originalPrismAnchorSourceImage :=
  (spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p

variable (q : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌)

private abbrev prismMateDiagonalStartAt :=
  (originalMateSquare P r W q 2).a

private def prismMateDiagonal₀At :
    Edge (prismMateDiagonalStartAt P r W q)
      (((spacesHom (P.stage b).diagonal).hom ≫
        (spacesHom (targetRefinement M dM K r)).hom).app (op ⦋0⦌)
          q) := by
  exact (originalMateSquare P r W q 2).h.ofEq rfl
    (edgeSource_eq_of_simplex_eq (originalMateSquare_lower P r W q))

private abbrev prismLastMateSquareAt :=
  originalMateSquare P r W q 0

private theorem prismMateDiagonal₁At_source :
    (prismLastMateSquareAt P r W q).a = prismMateDiagonalStartAt P r W q := by
  have h := nativePrismSquareAt_shared (nativeOriginalMatePrism P r) W.mateSource W.mateTarget q
  exact ((edgeSource_eq_of_simplex_eq h.1).trans (edgeSource_eq_of_simplex_eq h.2)).symm

private theorem prismMateDiagonal₁At_target :
    (prismLastMateSquareAt P r W q).b =
      ((spacesHom (P.stage a).diagonal).hom.app (op ⦋0⦌)
        q) :=
  edgeSource_eq_of_simplex_eq
    (originalMateSquare_upper P r W q)

private def prismEdgeCastWithSimplex {Y : SSet.{u}} {s t s' t' : Y _⦋0⦌}
    (e : Edge s t) (hs : s = s') (ht : t = t') :
    {e' : Edge s' t' // e'.edge = e.edge} :=
  ⟨e.ofEq hs ht, Edge.ofEq_edge e hs ht⟩

private abbrev prismMateDiagonal₁AtData :=
  prismEdgeCastWithSimplex (prismLastMateSquareAt P r W q).f
    (prismMateDiagonal₁At_source P r W q) (prismMateDiagonal₁At_target P r W q)

private abbrev prismMateDiagonal₁At := (prismMateDiagonal₁AtData P r W q).val

private theorem prismMateDiagonal₀At_edge :
    (prismMateDiagonal₀At P r W q).edge =
      (originalMateSquare P r W q 2).h.edge := rfl

private abbrev prismMateDiagonal₁At_edge := (prismMateDiagonal₁AtData P r W q).property

private abbrev originalPrismDiagonal₀ :=
  prismMateDiagonal₀At P r W (originalPrismAnchorSourceImage (K := K) (b := b) p)

private abbrev originalPrismDiagonal₁ :=
  prismMateDiagonal₁At P r W (originalPrismAnchorSourceImage (K := K) (b := b) p)

private abbrev originalPrismDiagonal₀_edge :=
  prismMateDiagonal₀At_edge P r W (originalPrismAnchorSourceImage (K := K) (b := b) p)

private abbrev originalPrismDiagonal₁_edge :=
  prismMateDiagonal₁At_edge P r W (originalPrismAnchorSourceImage (K := K) (b := b) p)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
