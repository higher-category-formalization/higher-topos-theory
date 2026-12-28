module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismReversePaths
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismClassPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismClassReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismPathCancellation
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalTargetRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverSplitMateRawStage

/-! The two pasted class equations on the actual native prism paths
give naturality of the reverse comparison in the refined target. -/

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

private abbrev OriginalPrismMiddleEquation :=
  @MiddlePrismClassEquation
    (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj
    (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).property
    _ _ _ _ _ (prismMiddlePath₀ P r p) (prismMiddlePath₁ P r W p)
    (originalPrismDiagonal₀ P r W p) (originalPrismDiagonal₁ P r W p)
    ((prismSourceMove (K := K) r p).map (spacesHom (P.stage a).diagonal).hom)

private abbrev OriginalPrismMateEquation :=
  homMk (originalPrismDiagonal₀ P r W p) ≫ homMk (prismMatePath₀ P r p) =
    homMk (originalPrismDiagonal₁ P r W p) ≫ homMk (prismMatePath₁ P (a := a) p)

private abbrev prismForwardLower :=
  homMk (prismMiddlePath₀ P r p) ≫ homMk (prismMatePath₀ P r p)

private abbrev prismForwardUpper :=
  homMk (prismMiddlePath₁ P r W p) ≫
    homMk (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation)
      ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌) (prismRefinedPoint (K := K) r p)))

private abbrev prismAugmentedMove :=
  homMk (((prismSourceMove (K := K) r p).map (spacesHom m).hom).map
    (spacesHom (originalStageAugmentation M dM K a)).hom)

private abbrev OriginalPrismForwardNaturality :=
  prismForwardLower P r p ≫ prismAugmentedMove (m := m) r p = prismForwardUpper P r W p

set_option maxHeartbeats 430000 in
private theorem originalPrismReverse_naturality_of_forward
    (H₀ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) b)
    (H₁ : OriginalPrismCompletedCylinder (M := M) (dM := dM) (m := m) a)
    (i₀ : OriginalPrismStageInverseClass (P.stage b).mateAugmentation (P.stage b).unitDiagonal H₀)
    (i₁ : OriginalPrismStageInverseClass (P.stage a).mateAugmentation (P.stage a).unitDiagonal H₁)
    (h : OriginalPrismForwardNaturality P r W p) :
    prismAugmentedMove (m := m) r p ≫ homMk (prismReverseUpper P r W p H₁) =
      homMk (prismReverseLower r p H₀) := by
  let Y := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).obj
  let hY : Y.KanComplex := (originalPrismLocalKan (M := M) (dM := dM) (K := K) a).property
  let hG := homotopyCategory_isGroupoid_of_kanComplex (X := Y)
  have h₀ := (Category.assoc _ _ _).trans (originalPrismReverseLower_inverse P r p H₀ i₀)
  have h₁ := (Category.assoc _ _ _).trans (originalPrismReverseUpper_inverse P r W p H₁ i₁)
  have hc := @localizationPrism_reverseMarkedClass Y.HomotopyCategory _ hG _ _ _ _
    (prismForwardLower P r p) (prismForwardUpper P r W p) (prismAugmentedMove (m := m) r p)
    (homMk (prismReverseLower r p H₀)) (homMk (prismReverseUpper P r W p H₁)) (𝟙 _) h h₀ h₁
  simpa only [Category.comp_id] using hc

end

end HigherToposTheory.HoyoisEquivalenceRecognition
