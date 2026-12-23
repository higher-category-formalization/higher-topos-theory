module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFreshFilteredNerve
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatFunctor
public import HigherToposTheory.Chapter3.MarkedPresheafScalarColimits

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D)

/-- The actual extended marked fat resolutions and their original
adjoint relabels preserve filtered colimits of original labels. -/
theorem relativeExtendedFatLabelDiagram_preservesFilteredColimitsOfShape {J : Type u}
    [SmallCategory J] [IsFiltered J] :
    PreservesColimitsOfShape J (relativeExtendedFatLabelDiagram F) where
  preservesColimit {K} := by
    constructor
    intro c hc
    let H := relativeExtendedFatLabelDiagram F
    refine ⟨isColimit_of_markedEvaluation (H.mapCocone c) (fun x ↦ ?_)⟩
    let E := evaluate x
    let : PreservesColimitsOfShape J (relativeTotalFreshMixedMarkedNerve F x) :=
      relativeTotalFreshMixedMarkedNerve_preservesFilteredColimitsOfShape F x
    let : PreservesColimitsOfShape J (H ⋙ E) :=
      preservesColimitsOfShape_of_natIso (relativeExtendedFatLabelEvaluationIso F x).symm
    exact isColimitOfPreserves (H ⋙ E) hc

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
