module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateRawLoopReadback

/-! Choose the common target apex path at the literal rectified anchor. -/

open CategoryTheory Opposite SSet Limits HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex HoyoisDegreeZero HoyoisFullDHI HoyoisLocalizedComparison
open VerdierClasses LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem exists_rawStageAnchorAugmentationLoop
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
    {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)
    (v : (simplicialPresheafMappingSpace a.obj.left F) _⦋0⦌) (p : (BaseMap X G) _⦋0⦌)
    (e : Edge ((simplicialPresheafMappingPostcomp a.obj.left η).app (op ⦋0⦌) v)
      (joinedPrismRestriction a p))
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialPresheafMappingPostcomp a.obj.left η) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (s : Edge (R.sourceLeg.app (op ⦋0⦌) (ULift.up v)) z) :
    letI := (spaces.vertexEquiv V).property
    ∃ t : Edge (R.globalChart.app (op ⦋0⦌) (ULift.up p)) ((spacesHom m).hom.app (op ⦋0⦌) z),
      PrismAugmentationLoop R.augmentation t (s.map (spacesHom m).hom)
        (homMk (SliceClassification.homEdge H (ULift.up v)) ≫
          homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e))) :=
  exists_rawStageAnchorApexPath R v p e H s

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

variable {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  (A : NativePrismPathCoordinates (K := K) z)

set_option maxHeartbeats 850000 in
private theorem exists_splitMateAnchorLoop
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)
    (e : PrismStrictStageEdge M dM K A.cover A.point g) :
    ∃ t : Edge (targetPoint M hMcof hMw dM K A g)
        ((spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom.app (op ⦋0⦌) z),
      OriginalPrismRawLoopAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw)
        A.cover (markedStageComparison M hMcof hMw dM K A.cover) A.point g e t A.anchor := by
  let R := splitTargetRawStage M hMcof hMw dM K A.cover
  let H := markedStageComparison M hMcof hMw dM K A.cover
  let v := simplicialPresheafMappingVertexEquiv _ _ A.point
  obtain ⟨t, ht⟩ := exists_rawStageAnchorAugmentationLoop R v g e H.raw A.anchor
  exact ⟨t, (originalPrismRawLoopAt_iff_stage A.cover A.point g e H t A.anchor).2 ht⟩

end

end HigherToposTheory.HoyoisEquivalenceRecognition
