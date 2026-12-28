module

public import HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeComparison
public import HigherToposTheory.Chapter7.HypercoverIndex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeComparison
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeLegAction
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedProbeRefinementAction

/-! Use the one original colimiting pointed cone with all of its
prescribed strict marked triangles. -/

open CategoryTheory Opposite SSet

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 2200

/-- The actual original marked source supplies the exact colimiting
probe comparison required by the raw positive sphere receiver. -/
public theorem nonempty_originalMarkedProbeComparison {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C} {X : C} (K : KanCat.{u}) {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)}
    (v : a.obj.left ⟶ (Functor.const Cᵒᵖ).obj K.obj) (n : ℕ) :
    Nonempty (OriginalMarkedProbeComparison K v n) := by
  obtain ⟨l, _, ha, hv, hl⟩ := exists_originalMarkedPointedCone K a v
  refine ⟨{
    diagram := originalMarkedProbeDiagram K a v l n
    cone := originalMarkedProbeCocone K a v l n
    colimit := isColimit_originalMarkedProbeCocone K a v l n
    stage := originalMarkedProbeStage K a v l hv n
    apex := originalMarkedProbeAnchor K a v l ha n
    refinement := ?_
    leg := ?_
  }⟩
  · intro j k f
    simpa only [originalProbeMarkedPoint, originalProbeMarkedMap, originalProbeStagePoint,
      originalProbeStageValue, originalProbeRefinement, markValue, markedWithApex_value, Sum.elim_inl]
      using exists_originalMarkedProbeRefinementAction K a v l hl hv n f
  · intro j
    have h := exists_originalMarkedProbeLegAction K a v l hl hv ha n j
    dsimp only [originalProbeMarkedPoint, originalProbeMarkedMap, originalProbeStagePoint,
      originalProbeStageValue, originalProbeNativeAnchor, originalProbeRadial,
      originalProbeForward, originalStrictMarkPoint, sourceApexPoint] at h ⊢
    exact h

end
end HigherToposTheory.HoyoisEquivalenceRecognition
