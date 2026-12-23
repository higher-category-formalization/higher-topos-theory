module

public import HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
public import HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedCanonicalUnstraighteningPasting
import all HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private abbrev originalDiagramPasting {A T S : SSet.{u}} (g : T ⟶ S)
    (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) (F : MarkedRealizedDiagram S) :=
  (sharpLabelTargetIso (coherentRealization.map g) (coherentRealization.map p)
      (coherentRealization.map a) (realizedEdge_w p g a h) F).symm

private theorem sharpLabelTargetIso_inv_eqToHom {A T S : SmallSimplicialCategory.{u}}
    (g : T ⟶ S) (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) (F : MarkedSimplicialPresheafDiagram S) :
    (sharpLabelTargetIso g p a h F).inv =
      eqToHom ((congrArg (fun k ↦ (restrict k).obj F) h).symm.trans
        (restrict_obj_comp_eq p g F).symm) := by
  subst a
  have he := markedRestrictionCompositionIso_hom_eqToHom p g F
  change 𝟙 _ ≫ (markedRestrictionCompositionIso g p).hom.app F = _
  exact (Category.id_comp _).trans he

private theorem originalDiagramPasting_hom_eqToHom {A T S : SSet.{u}} (g : T ⟶ S)
    (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) (F : MarkedRealizedDiagram S) :
    (originalDiagramPasting g p a h F).hom =
      eqToHom ((congrArg (fun k ↦ (restrict k).obj F) (realizedEdge_w p g a h)).symm.trans
        (restrict_obj_comp_eq (coherentRealization.map p) (coherentRealization.map g) F).symm) := by
  exact sharpLabelTargetIso_inv_eqToHom _ _ _ (realizedEdge_w p g a h) F

private theorem originalDiagramPasting_hom_unstraightening {A T S : SSet.{u}} (g : T ⟶ S)
    (p : A ⟶ T) (a : A ⟶ S) (h : p ≫ g = a) (F : MarkedRealizedDiagram S) :
    (markedUn (S := A)).map (originalDiagramPasting g p a h F).hom =
      (originalLocalEdgeIso p g a F h).hom :=
  (originalLocalEdgeIso_hom_eq p g a h F).symm


end
end HigherToposTheory
