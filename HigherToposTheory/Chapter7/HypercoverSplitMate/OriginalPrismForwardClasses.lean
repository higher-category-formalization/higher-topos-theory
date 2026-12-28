module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismClassSides
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MiddlePrismClassBoundary
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismEvaluatedIdentities
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismUpperPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismSecondDiagonalPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismDiagonalPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismSourcePath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismClassReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement

/-! The two particular pasted class equations on the original native
middle and mate prisms, at the literal stage point and its leg image. -/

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

set_option maxHeartbeats 200000 in
private theorem originalMiddlePrismClassBoundary :
    MiddlePrismClassBoundary (originalMiddleSquare P r W p 2) (originalMiddleSquare P r W p 1)
      (originalMiddleSquare P r W p 0) (prismMiddlePath₀ P r p) (prismMiddlePath₁ P r W p)
      (originalPrismDiagonal₀ P r W p)
      (prismMateDiagonal₁At P r W ((spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p))
      ((prismSourceMove (K := K) r p).map (spacesHom (P.stage a).diagonal).hom) := by
  have shared := nativePrismSquareAt_shared (nativeOriginalMiddlePrism P r) W.middleSource W.middleTarget p
  have ids := originalMiddlePrism_evaluatedIdentities P r W p
  exact ⟨shared.1, shared.2, ids.1, ids.2.1, ids.2.2,
    originalMiddlePrism_lowerClassSide P r W p, originalMiddlePrism_upperClassSide P r W p,
    originalMiddlePrism_diagonalClassSide₀ P r W p, originalMiddlePrism_diagonalClassSide₁ P r W p,
    originalMiddlePrism_sourceClassSide P r W p⟩

private abbrev originalMiddlePrism_classEquation :=
  middlePrismClassBoundary_equation (Y := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj)
    (originalMiddlePrismClassBoundary P r W p)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
