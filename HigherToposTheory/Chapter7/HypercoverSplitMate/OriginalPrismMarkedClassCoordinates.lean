module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismMarkedClassTransport
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismSourcePathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismMarkedClassTransport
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

/-! The exact local class equation for the specified original source path
and the comparison followed by the strict marked path. -/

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

private abbrev prismMarkedRefinedPoint :=
  originalComparisonStagePoint K a (r.hom.left ≫ v)

private abbrev prismMarkedLocalLower
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (s : PrismStrictStageEdge M dM K b v g) :=
  homMk (SliceClassification.homEdge H (originalComparisonStagePoint K b v)) ≫
    homMk (prismNativeStrictPath M dM K b v g s)

private abbrev prismMarkedUpperSourceCast :=
  congrArg (fun f : (spaces.vertexEquiv (largeTarget M dM (X := X) K)).obj ⟶
      (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj =>
    ((spacesHom m).hom ≫ f).app (op ⦋0⦌)
      ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismMarkedRefinedPoint (K := K) r v)))
    (targetRefinement_augmentation M dM K r).symm

private abbrev prismMarkedLocalUpper
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g) :=
  homMk ((SliceClassification.homEdge H (prismMarkedRefinedPoint (K := K) r v)).ofEq
    (prismMarkedUpperSourceCast (m := m) r v) rfl) ≫
    homMk ((prismNativeStrictPath M dM K a (r.hom.left ≫ v) g s').ofEq rfl
      (prismRefinedAugmentationPoint_eq r (prismGlobalPoint M dM K g)).symm)

private abbrev OriginalPrismMarkedLocalEquation
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (s : PrismStrictStageEdge M dM K b v g) (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g) :=
  (mapHomotopyCategory ((spacesHom (originalStageAugmentation M dM K b)).hom ≫
    (prismTargetMap (M := M) (dM := dM) (K := K) r))).map
      (homMk ((originalSourceRefinementPath K r v).map (spacesHom m).hom)) ≫
    prismMarkedLocalUpper (m := m) r v g H₁ s' =
  (mapHomotopyCategory (prismTargetMap (M := M) (dM := dM) (K := K) r)).map
    (prismMarkedLocalLower (m := m) v g H₀ s)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
