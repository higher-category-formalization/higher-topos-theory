module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateMarkedSourceReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateRawLoopReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateAnchorLoop
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalPrismMarkedLoopRefinement
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierStrictMarkSimplex
import all HigherToposTheory.Chapter7.HypercoverSplitReplacementChart

/-! The canonical pointed target paths on the original Book split mate. -/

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

private theorem exists_markedApexPaths_of_augmentationLoop
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
    {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)
    (v : (simplicialPresheafMappingSpace a.obj.left F) _⦋0⦌) (p : (BaseMap X G) _⦋0⦌)
    (e : Edge ((simplicialPresheafMappingPostcomp a.obj.left η).app (op ⦋0⦌) v)
      (joinedPrismRestriction a p))
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      ((SSet.uliftFunctor.{u + 1, u}).map (simplicialPresheafMappingPostcomp a.obj.left η) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (t : Edge (R.globalChart.app (op ⦋0⦌) (ULift.up p)) ((spacesHom m).hom.app (op ⦋0⦌) z))
    (s : Edge (R.sourceLeg.app (op ⦋0⦌) (ULift.up v)) z)
    (h : letI := (spaces.vertexEquiv V).property
      PrismAugmentationLoop R.augmentation t (s.map (spacesHom m).hom)
        (homMk (SliceClassification.homEdge H (ULift.up v)) ≫
          homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e)))) :
    ∃ Q : MarkedApexPaths R v p e H t, Q.source = s := by
  apply exists_markedApexPaths_with_source_of_class R v p e H t s
  simpa only [PrismAugmentationLoop, Category.assoc] using h

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

variable {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  (A : NativePrismPathCoordinates (K := K) z)

set_option maxHeartbeats 1200000 in
/-- Choose one actual target apex path and read its transport at each
strict refinement of the original rectified augmentation. -/
private theorem splitMate_markedTargetPaths
    (hRefine : OriginalPrismMarkedLoopRefinement (J := J) (X := X) (M := M) (K := K)
      (dM := dM) (hMcof := hMcof) (hMw := hMw)) :
    Nonempty (SplitMateMarkedTargetPaths M hMcof hMw dM K A) := by
  obtain ⟨g, ⟨e⟩⟩ := exists_splitStrictReplacementPath M hMcof hMw dM K A.cover A.point
  let ea : PrismStrictStageEdge M dM K A.cover A.point g := e
  obtain ⟨t, hAnchor⟩ := exists_splitMateAnchorLoop M hMcof hMw dM K A g ea
  refine ⟨⟨g, e, t, fun j => ?_⟩⟩
  let r := mark j
  let H' := markedStageComparison M hMcof hMw dM K j.obj.left
  let e' := originalMarkedCoefficientEdge M hMw dM K A.point g e j
  let q := markedSourcePath M hMcof hMw dM K A j
  let t' := markedTargetPath M hMcof hMw dM K A j g t
  have he : PrismStrictMarkRestriction r A.point g ea e' :=
    originalMarkedCoefficientEdge_simplex M hMw dM K A.point g e j
  have hm := hRefine r A.point g ea e' he t A.anchor q
    (splitMateMarkedSource_path_comp M hMcof hMw dM K A j) hAnchor
  have hloop := (originalPrismRawLoopAt_iff_stage j.obj.left (r.hom.left ≫ A.point) g e' H' t q).1 hm
  have ht' : t' = t := Edge.ext rfl
  let R := splitTargetRawStage M hMcof hMw dM K j.obj.left
  let v := simplicialPresheafMappingVertexEquiv _ _ (r.hom.left ≫ A.point)
  let Q (u : Edge (R.globalChart.app (op ⦋0⦌) (ULift.up g))
      ((spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom.app (op ⦋0⦌) z)) :=
    ∃ P : MarkedApexPaths R v g e' H'.raw u, P.source = q
  have hQ : Q t := exists_markedApexPaths_of_augmentationLoop R v g e' H'.raw t q hloop
  change Q t'
  exact (congrArg Q ht').mpr hQ


end

end HigherToposTheory.HoyoisEquivalenceRecognition
