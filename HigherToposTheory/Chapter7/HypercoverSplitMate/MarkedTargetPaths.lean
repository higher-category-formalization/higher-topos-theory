module

import HigherToposTheory.Chapter7.HypercoverNativePositive
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
import all HigherToposTheory.Chapter7.HypercoverSplitMateSphereSource
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMarkedApexReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismComparison
import all HigherToposTheory.Chapter7.HypercoverSplitMatePrismStage
import all HigherToposTheory.Chapter7.HypercoverPointedSource.NativePrismPathCoordinates
import all HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport

/-! The canonical raw target path condition needed by the pointed DHI
receiver at the original split mate. -/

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

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev splitTargetMate := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K

private abbrev splitTargetRawStage (a : Index (ObjectClass.split J X)) := splitMateVerdierStage M hMcof hMw dM K a

private def markedStageComparison (a : Index (ObjectClass.split J X)) :
    OriginalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a :=
  (exists_originalPrismRawComparison (M := M) (K := K) (dM := dM) (hMcof := hMcof) (hMw := hMw) a).choose

variable {z : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj _⦋0⦌}
  (A : NativePrismPathCoordinates (K := K) z)

private abbrev G := localCoefficient M dM K.obj

private abbrev targetPoint (p : (BaseMap X (G M dM K)) _⦋0⦌) :=
  (splitTargetRawStage M hMcof hMw dM K A.cover).globalChart.app (op ⦋0⦌) (ULift.up p)

private abbrev rawMarkedPoint (j : JoinedPrismMark A.cover) :=
  ULift.up (simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ A.point))

private def markedTargetPath (j : JoinedPrismMark A.cover) (p : (BaseMap X (G M dM K)) _⦋0⦌)
    (t : Edge (targetPoint M hMcof hMw dM K A p)
      ((spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom.app (op ⦋0⦌) z)) :=
  t.ofEq (congrArg (fun f => f.app (op ⦋0⦌) (ULift.up p))
    (splitMateVerdierStage_global_eq M hMcof hMw dM K A.cover j.obj.left)) rfl

private theorem markedSourceStart_eq (j : JoinedPrismMark A.cover) :
    nativePrismRawLegPoint ((mark j).hom.left ≫ A.point) =
      (splitTargetRawStage M hMcof hMw dM K j.obj.left).sourceLeg.app (op ⦋0⦌) (rawMarkedPoint K A j) := by
  rw [splitMateVerdierStage_sourceLeg]
  rfl

private def markedSourcePath (j : JoinedPrismMark A.cover) :=
  (A.paths.path j).ofEq (markedSourceStart_eq M hMcof hMw dM K A j) rfl

set_option maxHeartbeats 250000 in
/-- The target paths use the original strict replacement at the selected
source augmentation and the same target apex path at every mark. -/
structure SplitMateMarkedTargetPaths where
  point : (BaseMap X (G M dM K)) _⦋0⦌
  strictPath : Edge (simplicialPresheafMappingVertexEquiv _ _
    (A.point ≫ coefficientUnit M dM K.obj)) (joinedPrismRestriction A.cover point)
  apexPath : Edge (targetPoint M hMcof hMw dM K A point)
    ((spacesHom (splitTargetMate (J := J) (X := X) M hMcof hMw dM K)).hom.app (op ⦋0⦌) z)
  readback (j : JoinedPrismMark A.cover) :
    let R := splitTargetRawStage M hMcof hMw dM K j.obj.left
    let H := (markedStageComparison M hMcof hMw dM K j.obj.left).raw
    let e := originalMarkedCoefficientEdge M hMw dM K A.point point strictPath j
    let t := markedTargetPath M hMcof hMw dM K A j point apexPath
    let q := markedSourcePath M hMcof hMw dM K A j
    let v := simplicialPresheafMappingVertexEquiv _ _ ((mark j).hom.left ≫ A.point)
    ∃ P : MarkedApexPaths R v point e H t, P.source = q

end

end HigherToposTheory.HoyoisEquivalenceRecognition
