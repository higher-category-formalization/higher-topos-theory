module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismRawLoopAt
import all HigherToposTheory.Chapter7.HypercoverSplitMate.MarkedTargetPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierAnchorApexPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierApexPathReadback

/-! The raw prism loop has the literal Verdier augmentation and paths. -/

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
  {hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u}}
  {hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}

private abbrev stage (a : Index (ObjectClass.split J X)) :=
  splitMateVerdierStage M hMcof hMw dM K a

set_option maxHeartbeats 900000 in
private theorem originalPrismRawLoopAt_iff_stage
    (a : Index (ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (g : (PrismRawGlobal (X := X) M dM K) _⦋0⦌)
    (e : PrismStrictStageEdge M dM K a v g)
    (F : OriginalPrismRawComparison (M := M) (K := K) (dM := dM)
      (hMcof := hMcof) (hMw := hMw) a)
    {z : (originalPrismSourceApex (J := J) (X := X) K).obj _⦋0⦌}
    (t : Edge (prismGlobalPoint M dM K g)
      ((spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom.app (op ⦋0⦌) z))
    (q : Edge ((spacesHom (originalComponentLeg K a)).hom.app (op ⦋0⦌)
      (originalComparisonStagePoint K a v)) z) :
    let R := stage (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a
    let e' := rawStageStrictPath R
      (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)) (ULift.up g) (edgeULiftUp.{u + 1} e)
    letI := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
    OriginalPrismRawLoopAt (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a F v g e t q ↔
      PrismAugmentationLoop R.augmentation t
        (q.map (spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom)
        (homMk (SliceClassification.homEdge F.raw (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v))) ≫
          homMk e') := by
  let R := stage (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a
  let q' := rawStageStrictPath R
    (ULift.up (simplicialPresheafMappingVertexEquiv _ _ v)) (ULift.up g) (edgeULiftUp.{u + 1} e)
  have he : q'.edge = (originalPrismRawStrictPath a v g e).edge := rfl
  have hq : q' = originalPrismRawStrictPath a v g e := Edge.ext he
  let := (spaces.vertexEquiv (largeTarget M dM (X := X) K)).property
  let Q (s : PrismRawStrictStagePath g a v) :=
    PrismAugmentationLoop (spacesHom (originalStageAugmentation M dM K a)).hom t
      (q.map (spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom)
      (homMk (prismRawComparisonAt (M := M) (K := K) (dM := dM)
        (hMcof := hMcof) (hMw := hMw) a v F) ≫ homMk s)
  change Q (originalPrismRawStrictPath a v g e) ↔ Q q'
  exact Iff.of_eq (congrArg Q hq.symm)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
