module
public import HigherToposTheory.Chapter7.HypercoverIndex
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
public import HigherToposTheory.Chapter7.HypercoverPointedSource.RawSourceRefinementTransport
public import HigherToposTheory.Chapter7.VerdierMarkedSource
public import HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift
public import HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceStageGroups
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint

/-! Exact source coordinates shared by the compact probe proof and the
legacy raw sphere receiver. -/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (K : KanCat.{u})

abbrev OriginalProbeMarks (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :=
  VerdierClasses.Marked (A := HypercoverIndex.ObjectClass.split J X) a

abbrev OriginalProbeRaw (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :=
  simplicialPresheafMappingSpace b.obj.left ((Functor.const Cᵒᵖ).obj K.obj)

abbrev originalProbeRawPoint {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    (OriginalProbeRaw K b) _⦋0⦌ := simplicialPresheafMappingVertexEquiv _ _ v

/-- The Kan stage used by the original marked pointed cone. -/
def originalProbeStageValue (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) : KanCat.{u+1} :=
  spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage b))

/-- The literal raw stage map completed in the native source chart. -/
def originalProbeStagePoint {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    (originalProbeStageValue K b).obj _⦋0⦌ :=
  originalComparisonStagePoint K b v

/-- The exact raw-to-completed simplicial map of the original source. -/
def originalProbeStageChart (b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    (SSet.uliftFunctor.{u+1,u}).obj (OriginalProbeRaw K b) ⟶ (originalProbeStageValue K b).obj :=
  rawToStage (largeStrictDiagram_stage K b)

theorem originalProbeStageChart_point {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) :
    (originalProbeStageChart K b).app (op ⦋0⦌) (ULift.up (originalProbeRawPoint K v)) =
      originalProbeStagePoint K v :=
  rawPoint_in_stage K v

/-- Stage group equivalence from the exact raw sphere group. -/
def originalProbeStageChartGroup {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) (n : ℕ) :
    SimplicialHomotopyGroup (OriginalProbeRaw K b) (n + 1) (originalProbeRawPoint K v) ≃
      SimplicialHomotopyGroup (originalProbeStageValue K b).obj (n + 1) (originalProbeStagePoint K v) :=
  originalSourceStageGroupEquiv K b v n

theorem originalProbeStageChartGroup_apply {b : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}
    (v : b.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) (n : ℕ)
    (c : SimplicialHomotopyGroup (OriginalProbeRaw K b) (n + 1) (originalProbeRawPoint K v)) :
    originalProbeStageChartGroup K v n c =
      map (originalProbeStageChart K b) (originalProbeStagePoint K v) (originalProbeStageChart_point K v)
        (uliftMap _ _ _ c) :=
  originalSourceStageGroupEquiv_apply K b v n c

end
end HigherToposTheory.HoyoisEquivalenceRecognition
