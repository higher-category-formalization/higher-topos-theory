module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismEvaluatedIdentities
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismUpperPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismSecondDiagonalPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismDiagonalPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismSourcePath
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement

/-! The specified middle prism sides in the endpoint types used for class pasting. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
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

private theorem originalMiddlePrism_lowerClassSide :
    (originalMiddleSquare P r W p 2).k.edge = (prismMiddlePath₀ P r p).edge :=
  originalMiddleSquare_lower P r W p

private theorem originalMiddlePrism_upperClassSide :
    (originalMiddleSquare P r W p 0).g.edge = (prismMiddlePath₁ P r W p).edge :=
  (originalMiddleSquare_upper P r W p).trans (prismMiddlePath₁_edge P r W p).symm

private theorem originalMiddlePrism_diagonalClassSide₀ :
    (originalMiddleSquare P r W p 2).g.edge = (originalPrismDiagonal₀ P r W p).edge :=
  (originalPrism_diagonalPath₀ P r W p).trans (originalPrismDiagonal₀_edge P r W p).symm

private abbrev originalMiddlePrism_diagonalClassSide₁ :=
  (originalPrism_diagonalPath₁ P r W p).trans
    (prismMateDiagonal₁At_edge P r W ((spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p)).symm

private theorem originalMiddlePrism_sourceClassSide :
    (originalMiddleSquare P r W p 0).k.edge =
      ((prismSourceMove (K := K) r p).map (spacesHom (P.stage a).diagonal).hom).edge :=
  originalMiddleSquare_source P r W p

end

end HigherToposTheory.HoyoisEquivalenceRecognition
