module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedLocalClass
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceConePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism

/-! Read the transported native class in the augmentation-loop coordinates. -/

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
  (W : OriginalLocalizationPrismCharts P r)
  (v : b.obj.left ⟶ constantCoefficient K.obj) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)

variable (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁)
    (s : PrismStrictStageEdge M dM K b v g) (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)
  (hs : PrismStrictMarkRestriction r v g s s')

include W i₀ i₁ hs in
set_option maxHeartbeats 850000 in
private theorem originalPrismMarked_localEquation :
    OriginalPrismMarkedLocalEquation (m := m) r v g H₀ H₁ s s' := by
  have h := originalPrismMarked_localClass (m := m) P r W v g H₀ H₁ i₀ i₁ s s' hs
  dsimp only [originalPrismMarkedTransportData] at h
  dsimp only [OriginalPrismMarkedLocalEquation, prismMarkedLocalUpper, prismMarkedLocalLower,
    prismMarkedUpperSourceCast, prismRefinedAugmentationPoint_eq]
  dsimp only [HoyoisDegreeZero.originalLiftedStage,
    HoyoisDegreeZero.liftedComparisonIndex, largeComparisonIndex, largeStrictDiagram, originalLiftedStage,
    originalComparisonSource, largeTarget, sourceApexPoint] at h ⊢
  exact h

end

end HigherToposTheory.HoyoisEquivalenceRecognition
