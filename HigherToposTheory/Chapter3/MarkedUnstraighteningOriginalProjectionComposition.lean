module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjectionPasting
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjectionPasting
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

variable {A B C : SSet.{u}} (p : A ⟶ B) (q : B ⟶ C)
  (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj C))

private abbrev realizedRestrictionPastingIso :
    restrict (coherentRealization.map (p ≫ q)) ≅
      restrict (coherentRealization.map q) ⋙ restrict (coherentRealization.map p) :=
  eqToIso (congrArg restrict (coherentRealization.map_comp p q)) ≪≫
    markedRestrictionCompositionIso (coherentRealization.map q) (coherentRealization.map p)

private theorem originalUnstraighteningProjection_eq_label :
    originalUnstraighteningProjection (p ≫ q) F =
      unstraighteningLabelProjection (p ≫ q) (coherentRealization.map (p ≫ q)) (𝟙 _) (𝟙 _)
        (realizedBoundaryEq (p ≫ q)) F := rfl

/-- The original unstraightening projection across a composite
agrees with the pasted original marked projections. -/
private theorem originalUnstraighteningProjection_comp_exact :
    originalUnstraighteningProjection (p ≫ q) F =
      (basePush (p ≫ q)).map
        ((markedUn (S := A)).map ((realizedRestrictionPastingIso p q).hom.app F)) ≫
      (labelPushPastingIso p q).hom.app
        ((markedUn (S := A)).obj ((restrict (coherentRealization.map q) ⋙
          restrict (coherentRealization.map p)).obj F)) ≫
      (basePush q).map (originalUnstraighteningProjection p ((restrict (coherentRealization.map q)).obj F)) ≫
        originalUnstraighteningProjection q F := by
  exact unstraighteningLabelProjection_paste_of_eq p (coherentRealization.map p) (𝟙 _) (𝟙 _)
    (realizedBoundaryEq p) q (coherentRealization.map q) (𝟙 _) (realizedBoundaryEq q) F
    (coherentRealization.map_comp p q) (realizedBoundaryEq (p ≫ q))

end
end HigherToposTheory
