module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointComponentPasting
public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirstMate
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointComponentPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointConeComponents
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeFirstMate
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangePointParameters
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory Limits SSet
open scoped Simplicial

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

private abbrev bareComponent {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (d : F ⟶ G) (x : B) :=
  (component d x).hom

private theorem bareComponent_comp {B : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} (d : F ⟶ G) (e : G ⟶ H) (x : B) :
    bareComponent (d ≫ e) x = bareComponent d x ≫ bareComponent e x :=
  congrArg MarkedSSet.Hom.hom ((evaluate x).map_comp d e)

private theorem bareComponent_restrict {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
    {F G : MarkedSimplicialPresheafDiagram D} (d : F ⟶ G) (x : B) :
    bareComponent ((restrict i).map d) x = bareComponent d (i.obj x) := by
  exact SimplicialPresheafDiagram.restrict_component i d.hom x

private theorem pointParameterProjectionViaPushforward_eq (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    pointParameterProjectionViaPushforward p A X =
      pointProbeCompare p ((markedAttachmentProduct A).obj X) ≫ pointParameterProjection A X := by
  let Y := (markedAttachmentProduct A).obj X
  let L := pointStraightening
  let e := L.mapIso ((collapsePushforwardIso p).app Y)
  let f := pointParameterProjectionViaPushforward p A X
  let g := pointParameterProjection A X
  have h : e.hom ≫ f = g := pointParameterProjectionViaPushforward_comp p A X
  exact (e.eq_inv_comp).mpr h

private theorem normalizedPointProjection_component (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    (x : coherentRealization.obj T) :
    bareComponent (normalizedPointProjection A X) x =
      bareComponent (baseChangeUnitToPoint ((markedAttachmentProduct A).obj X)) x ≫
        bareComponent (pointParameterProjection A X) ((collapse T).obj x) := by
  rw [normalizedPointProjection_eq, bareComponent_comp, bareComponent_comp, bareComponent_restrict]
  have h : bareComponent ((constantParameterIso (S := T) A).inv) x = 𝟙 A.obj :=
    congrArg MarkedSSet.Hom.hom (constantParameterIso_inv_component A x)
  rw [h]
  let f := bareComponent (baseChangeUnitToPoint ((markedAttachmentProduct A).obj X)) x
  let g := bareComponent (pointParameterProjection A X) ((collapse T).obj x)
  exact congrArg (f ≫ ·) (Category.comp_id g)

private theorem markedPushforwardPointProjection_component (A : MarkedSSet.{u}) (X : MarkedSSetOver T)
    (y : coherentRealization.obj S) :
    bareComponent (markedPushforwardPointProjection p A X) y =
      bareComponent (baseChangeUnitToPoint (intermediateProbe p ((markedAttachmentProduct A).obj X))) y ≫
        bareComponent (pointProbeCompare p ((markedAttachmentProduct A).obj X)) ((collapse S).obj y) ≫
        bareComponent (pointParameterProjection A X) ((collapse S).obj y) := by
  rw [markedPushforwardPointProjection_eq, bareComponent_comp, bareComponent_comp, bareComponent_restrict]
  have h : bareComponent ((constantParameterIso (S := S) A).inv) y = 𝟙 A.obj :=
    congrArg MarkedSSet.Hom.hom (constantParameterIso_inv_component A y)
  rw [h]
  let z := (collapse S).obj y
  let f := bareComponent (baseChangeUnitToPoint (intermediateProbe p ((markedAttachmentProduct A).obj X))) y
  let g := bareComponent (pointParameterProjectionViaPushforward p A X) z
  have hg : g = bareComponent (pointProbeCompare p ((markedAttachmentProduct A).obj X)) z ≫
      bareComponent (pointParameterProjection A X) z :=
    (congrArg (fun a ↦ bareComponent a z) (pointParameterProjectionViaPushforward_eq p A X)).trans
      (bareComponent_comp _ _ z)
  exact congrArg (f ≫ ·) ((Category.comp_id g).trans hg)

/-- The two original restriction mates of the marked scalar first
projection agree on every labelled marked Hom. -/
private theorem markedScalarChange_firstMate (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    normalizedPointProjection A X ≫ markedConstantRestriction (coherentRealization.map p) A =
      actualTensorBaseChangeUnit p A X ≫ (restrict (coherentRealization.map p)).map
        (markedPushforwardPointProjection p A X) := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  change bareComponent (normalizedPointProjection A X ≫ markedConstantRestriction (coherentRealization.map p) A) x =
    bareComponent (actualTensorBaseChangeUnit p A X ≫
      (restrict (coherentRealization.map p)).map (markedPushforwardPointProjection p A X)) x
  have h : bareComponent (markedConstantRestriction (coherentRealization.map p) A) x = 𝟙 A.obj :=
    congrArg MarkedSSet.Hom.hom (markedConstantRestriction_component (coherentRealization.map p) A x)
  rw [bareComponent_comp, bareComponent_comp, bareComponent_restrict, h]
  let f := bareComponent (normalizedPointProjection A X) x
  let u := bareComponent (actualTensorBaseChangeUnit p A X) x
  let y := (coherentRealization.map p).obj x
  let z := (collapse S).obj y
  let g := bareComponent (markedPushforwardPointProjection p A X) y
  let Z := (markedAttachmentProduct A).obj X
  have hg : g = bareComponent (baseChangeUnitToPoint (intermediateProbe p Z)) y ≫
      bareComponent (pointProbeCompare p Z) z ≫ bareComponent (pointParameterProjection A X) z :=
    markedPushforwardPointProjection_component p A X y
  exact (Category.comp_id f).trans ((normalizedPointProjection_component A X x).trans
    ((originalPointComponent_pasting p Z x A (pointParameterProjection A X)).symm.trans
      (congrArg (u ≫ ·) hg).symm))

/-- The actual marked tensor comparison commutes with base change
for every marked parameter and every original probe over the base. -/
private theorem markedScalarChange (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X = markedScalarChangeViaGlobal p A X :=
  (markedScalarChange_iff_firstMate p A X).mpr (markedScalarChange_firstMate p A X)

end
end HigherToposTheory
