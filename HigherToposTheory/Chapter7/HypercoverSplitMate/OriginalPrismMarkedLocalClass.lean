module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedClassCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.PrismMarkedClassTransportData
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismStrictPathRestriction
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismSourcePathReadback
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
set_option maxHeartbeats 1050000
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r)
  (v : b.obj.left ⟶ constantCoefficient K.obj) (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)

private theorem prismReverseUpper_refined_simplex
    (H : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a) :
    (prismReverseUpper P r W (originalComparisonStagePoint K b v) H).edge =
      (SliceClassification.homEdge H (prismMarkedRefinedPoint (K := K) r v)).edge := by
  let p := originalComparisonStagePoint K b v
  refine (Edge.ofEq_edge (SliceClassification.homEdge H (prismRefinedPoint (K := K) r p)) rfl
    (originalMiddlePrism_coefficientPoint P r W p).symm).trans ?_
  exact congrArg (fun y => (SliceClassification.homEdge H y).edge)
    (originalStageRefinement_point K r v)

variable (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁)
    (s : PrismStrictStageEdge M dM K b v g) (s' : PrismStrictStageEdge M dM K a (r.hom.left ≫ v) g)
  (hs : PrismStrictMarkRestriction r v g s s')

private abbrev originalPrismMarked_nativeClass :=
  originalPrismReverse_naturality_with_mark (C := C) (J := J) (X := X) (M := M)
    (dM := dM) (K := K) (m := m) (a := a) (b := b) P r W v g s s' H₀ H₁ i₀ i₁ hs

private def originalPrismMarkedTransportData :
    PrismMarkedClassTransportData (spacesHom m).hom
      (spacesHom (originalStageAugmentation M dM K b)).hom
      (spacesHom (originalStageAugmentation M dM K a)).hom
      (prismTargetMap (M := M) (dM := dM) (K := K) r) := by
  let p := originalComparisonStagePoint K b v
  let A₀ := (spacesHom (originalStageAugmentation M dM K b)).hom
  let A₁ := (spacesHom (originalStageAugmentation M dM K a)).hom
  let ρ := prismTargetMap (M := M) (dM := dM) (K := K) r
  let x := (spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p
  let y := (spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismRefinedPoint (K := K) r p)
  let y' := (spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismMarkedRefinedPoint (K := K) r v)
  let c₀ := (spacesHom (originalStageCoefficient M dM K b)).hom.app (op ⦋0⦌) p
  let c₁ := (spacesHom (originalStageCoefficient M dM K a)).hom.app (op ⦋0⦌) (prismMarkedRefinedPoint (K := K) r v)
  let q := prismSourceMove (K := K) r p
  let q' := originalSourceRefinementPath K r v
  let hb := SliceClassification.homEdge H₀ p
  let ha :=
    SliceClassification.homEdge H₁ (prismMarkedRefinedPoint (K := K) r v)
  let hy : y = y' := congrArg ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌))
    (originalStageRefinement_point K r v)
  let s₀ := prismNativeStrictPath M dM K b v g s
  let s₁ := prismNativeStrictPath M dM K a (r.hom.left ≫ v) g s'
  let H₀' := prismReverseLower r p H₀
  let H₁' := prismReverseUpper P r W p H₁
  let s₀' := prismStrictPathLower r v g s
  let s₁' := prismStrictPathUpper P r W v g s'
  let hH₀ := (prismReverseLowerData r p H₀).property
  let hs₀ := (prismStrictPathLowerData r v g s).property
  let hs₁ := (prismStrictPathUpperData P r W v g s').property
  refine @PrismMarkedClassTransportData.mk _ _ _ _ (spacesHom m).hom A₀ A₁ ρ
    (targetRefinement_augmentation M dM K r) x y y' (prismGlobalPoint M dM K g) c₀ c₁
    q q' hy ?_ hb H₁' ha ?_ ?_ s₀ s₁ H₀' s₀' s₁' hH₀ hs₀ hs₁
  · exact originalPrismSourcePath_readback K r v
  · exact prismReverseUpper_refined_simplex P r W v H₁
  · exact prismStrictPath_refinedCoefficient P r W v

include i₀ i₁ hs in
private theorem originalPrismMarked_nativeClass_of_transportData :
    PrismMarkedNativeClass (originalPrismMarkedTransportData P r W v g H₀ H₁ s s') := by
  have h := originalPrismMarked_nativeClass (m := m) P r W v g H₀ H₁ i₀ i₁ s s' hs
  exact h

private abbrev originalPrismMarked_localClass :=
  prismMarkedClassTransportData_equation (originalPrismMarkedTransportData P r W v g H₀ H₁ s s')
    (originalPrismMarked_nativeClass_of_transportData P r W v g H₀ H₁ i₀ i₁ s s' hs)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
