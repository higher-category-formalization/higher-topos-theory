module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
public import HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedUnstraighteningRefinedSharpRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

public section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

private abbrev MarkedRealizedDiagram (S : SSet.{u}) :=
  MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

variable {A B P : SSet.{u}} (j : A ⟶ B) (i : B ⟶ P) (u : A ⟶ P)

private theorem realizedEdge_w (h : j ≫ i = u) :
    coherentRealization.map j ≫ coherentRealization.map i = coherentRealization.map u :=
  (coherentRealization.map_comp j i).symm.trans (congrArg coherentRealization.map h)

private abbrev realizedLocalDiagram {X Y : SSet.{u}} (p : X ⟶ Y) (F : MarkedRealizedDiagram Y) :=
  (restrict (coherentRealization.map p)).obj F

/-- For an exact realized edge, the refined original sharp unstraightening
map commutes with the sharp restrictions in both the original projective
and original marked slice models. -/
private theorem originalSharpEnd_realizedLabelEdge
    (h : j ≫ i = u) (G : MarkedRealizedDiagram P)
    {X : MarkedRealizedDiagram A} {Y : MarkedRealizedDiagram B}
    (c : X ⟶ (restrict (coherentRealization.map j)).obj Y) :
    let d : (restrict (coherentRealization.map j)).obj (realizedLocalDiagram i G) ⟶ realizedLocalDiagram u G :=
      (sharpLabelTargetIso (coherentRealization.map i) (coherentRealization.map j) (coherentRealization.map u)
        (realizedEdge_w j i u h) G).hom
    sharpLabelEdgeMap (coherentRealization.map i) (coherentRealization.map j) (coherentRealization.map u)
        (realizedEdge_w j i u h) G c ≫
      coherentMarkedUnstraighteningOriginalSharpEnd X (realizedLocalDiagram u G) =
    coherentMarkedUnstraighteningOriginalSharpEnd Y (realizedLocalDiagram i G) ≫
      refinedSharpSliceRestriction j Y (realizedLocalDiagram i G) X (realizedLocalDiagram u G) c d := by
  intro d
  exact originalSharpEnd_refinedRestriction j Y (realizedLocalDiagram i G) X (realizedLocalDiagram u G) c d

end
end HigherToposTheory
