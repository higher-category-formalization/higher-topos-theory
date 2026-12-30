module

public import HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
public import HigherToposTheory.Chapter3.SequentialKanLimitComparison
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinement
import all HigherToposTheory.Chapter3.MarkedSharpSequentialRefinedTowers
import all HigherToposTheory.Chapter3.MarkedSharpSequentialSliceComparison
import all HigherToposTheory.Chapter3.MarkedSharpRestrictedSequentialLabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRestrictedContinuousSharp
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndColimits
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalMatchingLimit
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatCartesian

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open scoped SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram
open MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {S : SSet.{u}} (K : ℕ ⥤ Over S) (F G : AmbientDg S)

private def sequentialExtendedToRestrictedIso :
    originalExtendedSharp F G ≅ restrictedRealizedLabelSharp F G :=
  originalExtendedToRestrictedRealizedLabelIso F G

private def isLimit_sequentialOriginalSharpTower {c : Cocone K} (hc : IsColimit c) :
    IsLimit ((restrictedRealizedLabelSharp F G).mapCone c.op) := by
  let R := relativeRealizedMarkedFatDiagram F
  let T := markedSharpEndSourceFunctor G
  let e : ℕ ≌ ULift.{u} ℕ := ULift.orderIso.symm.equivalence
  let : CategoryTheory.IsFiltered (ULift.{u} ℕ) := CategoryTheory.IsFiltered.of_equivalence e
  let : PreservesColimitsOfShape (ULift.{u} ℕ) R :=
    relativeRealizedMarkedFatDiagram_preservesFilteredColimits F
  let : PreservesColimitsOfShape ℕ R := preservesColimitsOfShape_of_equiv e.symm R
  have hCol : IsColimit (R.mapCocone c) := isColimitOfPreserves R hc
  have hLim : IsLimit (T.mapCone (R.mapCocone c).op) :=
    isLimit_markedSharpEndSourceFunctor_of_isColimit G hCol
  exact isLimit_mapCone_of_natIso (sequentialExtendedToRestrictedIso F G) c.op
    (isLimit_mapCone_op_comp R T c hLim)

end
end HigherToposTheory
