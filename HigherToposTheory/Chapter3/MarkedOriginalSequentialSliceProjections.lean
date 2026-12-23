module
public import HigherToposTheory.Chapter3.MarkedOriginalSequentialDiagramProjections
import all HigherToposTheory.Chapter3.MarkedOriginalSequentialDiagramProjections
import all HigherToposTheory.Chapter3.MarkedSequentialUnstraighteningProjectionExact
import all HigherToposTheory.Chapter3.MarkedOriginalObjectModelData
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit

section
open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
universe u
namespace HigherToposTheory
open MarkedSSet MarkedSimplicialPresheafDiagram
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private theorem originalSliceImageProjection_trivial
    (M : MarkedOriginalObjectModelData.{u}) {T S : SSet.{u}} (g : T ⟶ S)
    (H : MarkedRealizedDiagram S) {F : MarkedRealizedDiagram T}
    (q : realizedLocalDiagram g H ⟶ F) (h : projectiveTrivialFibrations (coherentRealization.obj T) q) :
    letI := M.slice T
    trivialFibrations (MarkedSSetOver T) (originalSliceImageProjection g H q) := by
  let : ModelCategory (MarkedSSetOver T) := M.slice T
  let : ModelCategory (MarkedRealizedDiagram T) := M.projective (coherentRealization.obj T)
  let z := (canonicalUnstraighteningIso g H).hom
  let u := (markedUn (S := T)).map q
  have hq : trivialFibrations (MarkedRealizedDiagram T) q := (M.projective_trivialFibrations _).symm ▸ h
  have hu : trivialFibrations (MarkedSSetOver T) u := (M.quillen T).map_trivialFibration q hq
  exact (trivialFibrations (MarkedSSetOver T)).comp_mem z u
    ((trivialFibrations (MarkedSSetOver T)).of_isIso z) hu

private theorem MarkedOriginalObjectModelData.unstraightenedGlobal_fibrant
    (M : MarkedOriginalObjectModelData.{u}) {S : SSet.{u}} (H : MarkedRealizedDiagram S) :
    letI := M.projective (coherentRealization.obj S); letI := M.slice S
    IsFibrant H → IsFibrant (unstraightenedGlobal H) := by
  let : ModelCategory (MarkedSSetOver S) := M.slice S
  let : ModelCategory (MarkedRealizedDiagram S) := M.projective (coherentRealization.obj S)
  intro hH
  let : IsFibrant H := hH
  exact (M.quillen S).isFibrant_rightObj H

end
end HigherToposTheory
