module

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirst
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private def normalizedPointProjection (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    (stId S).obj ((markedAttachmentProduct A).obj X) ⟶ constant A :=
  first A X ≫ parameterComparison A ≫ (constantParameterIso (S := S) A).inv

private def markedPushforwardPointProjection (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (stId S).obj ((basePush p).obj ((markedAttachmentProduct A).obj X)) ⟶ constant A :=
  (stId S).map ((markedAttachmentProductPushforwardIso p A).hom.app X) ≫
    normalizedPointProjection A ((basePush p).obj X)

private def actualTensorBaseChangeUnit (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :=
  markedBaseChangeUnit p (coherentRealization.map p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) ((markedAttachmentProduct A).obj X)

end
end HigherToposTheory
