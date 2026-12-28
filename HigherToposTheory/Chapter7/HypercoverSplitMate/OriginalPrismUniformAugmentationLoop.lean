module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismAugmentationLoopCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedApexClassCoherence
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismSourcePathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismAugmentationLoopCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedApexClassCoherence
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismComparisonNaturality
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismLocalClassReceiver
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismReversePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.CompletedStrictMarkRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Transport one chosen target apex loop to an original strict refinement. -/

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

set_option maxHeartbeats 240000 in
private theorem originalPrism_refinedAugmentationLoop
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (s : PrismStrictStageEdge M dM K b v g) (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)
    (hd : OriginalPrismMarkedLocalEquation (m := m) r v g H₀ H₁ s s')
    {z : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌}
    (t : Edge (prismGlobalPoint M dM K g) ((spacesHom m).hom.app (op ⦋0⦌) z))
    (q₀ : Edge (originalPrismAnchorSourceImage (K := K) (b := b) (originalComparisonStagePoint K b v)) z)
    (q₁ : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌)
      (prismMarkedRefinedPoint (K := K) r v)) z)
    (hq : homMk (originalSourceRefinementPath K r v) ≫ homMk q₁ = homMk q₀)
    (h₀ : letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
      PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K b)).hom t
        (q₀.map (spacesHom m).hom) (prismMarkedLocalLower (m := m) v g H₀ s)) :
    letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
    PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom t
      (q₁.map (spacesHom m).hom)
      (homMk (SliceClassification.homEdge H₁ (prismMarkedRefinedPoint (K := K) r v)) ≫
        homMk (prismNativeStrictPath M dM K a (r.hom.left ≫ v) g s')) := by
  let hKan := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
  let A₀ := (spacesHom (originalStageAugmentation M dM K b)).hom
  let ρ := prismTargetMap (M := M) (dM := dM) (K := K) r
  let f := (spacesHom m).hom
  let q := originalSourceRefinementPath K r v
  have hqs := congrArg ((mapHomotopyCategory f).map) hq
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk] at hqs
  apply prismAugmentationLoop_change_map (targetRefinement_augmentation M dM K r)
  exact augmentationLoop_of_refinement A₀ ρ t (q.map f) (q₀.map f) (q₁.map f)
    (prismMarkedLocalLower (m := m) v g H₀ s)
    (prismMarkedLocalUpper (m := m) r v g H₁ s') hqs hd h₀

end

end HigherToposTheory.HoyoisEquivalenceRecognition
