module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismForwardCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrism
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

private abbrev prismRefinedPoint :=
  (spacesHom (sourceStageRefinement K r)).hom.app (op ⦋0⦌) p

private abbrev prismTargetMap := (spacesHom (targetRefinement M dM K r)).hom

private abbrev prismSourceMove :=
  SliceClassification.homEdge (specifiedTriangleHomotopy (originalSourceConeTriangle K r)) p

private abbrev prismMiddlePath₀ :=
  (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage b).unitDiagonal) p).map
    (prismTargetMap (M := M) (dM := dM) (K := K) r)

private abbrev prismMiddlePath₁BeforeCast :=
  SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).unitDiagonal)
    (prismRefinedPoint (K := K) r p)

private abbrev prismMiddlePath₁ :=
  (prismMiddlePath₁BeforeCast P r p).ofEq (originalMiddlePrism_coefficientPoint P r W p).symm rfl

private abbrev prismMiddlePath₁_edge :=
  Edge.ofEq_edge (prismMiddlePath₁BeforeCast P r p) (originalMiddlePrism_coefficientPoint P r W p).symm rfl

variable (q : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌)

private abbrev prismMatePath₀AtBeforeCast :=
  (SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage b).mateAugmentation)
    q).map
      (prismTargetMap (M := M) (dM := dM) (K := K) r)

private abbrev prismMatePath₀At_target :=
  congrArg (fun A => ((spacesHom m).hom ≫ A).app (op ⦋0⦌)
    q) (targetRefinement_augmentation M dM K r)

private abbrev prismMatePath₀At :=
  (prismMatePath₀AtBeforeCast P r q).ofEq rfl (prismMatePath₀At_target (m := m) r q)

private abbrev prismMatePath₀At_edge :=
  Edge.ofEq_edge (prismMatePath₀AtBeforeCast P r q) rfl (prismMatePath₀At_target (m := m) r q)

private abbrev prismMatePath₁At :=
  SliceClassification.homEdge (specifiedTriangleHomotopy (P.stage a).mateAugmentation)
    q


private abbrev prismMatePath₀ :=
  prismMatePath₀At P r (originalPrismAnchorSourceImage (K := K) (b := b) p)

private abbrev prismMatePath₀_edge :=
  prismMatePath₀At_edge P r (originalPrismAnchorSourceImage (K := K) (b := b) p)

private abbrev prismMatePath₁ :=
  prismMatePath₁At P (a := a) (originalPrismAnchorSourceImage (K := K) (b := b) p)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
