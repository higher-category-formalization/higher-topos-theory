module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalSquare
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpRestriction
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpNaturality

section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev originalDirectSliceRestriction {T S : SSet.{u}} (g : T ⟶ S)
    (F G : MarkedRealizedDiagram S) :
    (sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G) : SSet.{u}) ⟶
      (sharpMapOver (unstraightenedLocal g F) (unstraightenedLocal g G) : SSet.{u}) :=
  sharpMapOverRestriction (g := g) (isPullback_originalUnstraighteningProjection g F)
    (isPullback_originalUnstraighteningProjection g G)

/-- Naturality of the original sharp unstraightening on a direct
restriction followed by the original local projection. -/
private theorem originalSharpApexRestriction_natural {T S : SSet.{u}}
    (g : T ⟶ S) (F G : MarkedRealizedDiagram S) (X : MarkedRealizedDiagram T)
    (b : X ⟶ realizedLocalDiagram g F) :
    sharpEndDirectRefinement (coherentRealization.map g) G b ≫
      coherentMarkedUnstraighteningOriginalSharpEnd X (realizedLocalDiagram g G) =
        coherentMarkedUnstraighteningOriginalSharpEnd F G ≫
          originalDirectSliceRestriction g F G ≫
            sharpMapOverPrecomp ((markedUn (S := T)).map b) (unstraightenedLocal g G) := by
  let R := markedSharpDiagramEndRestriction (coherentRealization.map g) F G
  let a := markedSharpEndPrecomp b (realizedLocalDiagram g G)
  let U := coherentMarkedUnstraighteningOriginalSharpEnd X (realizedLocalDiagram g G)
  let V := coherentMarkedUnstraighteningOriginalSharpEnd (realizedLocalDiagram g F) (realizedLocalDiagram g G)
  let W := coherentMarkedUnstraighteningOriginalSharpEnd F G
  let m := sharpMapOverPrecomp ((markedUn (S := T)).map b) (unstraightenedLocal g G)
  let s := originalDirectSliceRestriction g F G
  have ha : a ≫ U = V ≫ m := originalSharpEnd_precomp b
  have hs : W ≫ s = R ≫ V := originalSharpEnd_restriction g F G
  change (R ≫ a) ≫ U = W ≫ s ≫ m
  calc
    _ = R ≫ (a ≫ U) := Category.assoc _ _ _
    _ = R ≫ (V ≫ m) := congrArg (R ≫ ·) ha
    _ = (R ≫ V) ≫ m := (Category.assoc _ _ _).symm
    _ = (W ≫ s) ≫ m := congrArg (· ≫ m) hs.symm
    _ = _ := Category.assoc _ _ _

end
end HigherToposTheory
