module

public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnitNaturality
public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalPointParameterPasting
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnitNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeMateTerms
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeUnit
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
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private theorem constantParameterIso_inv_component (A : MarkedSSet.{u}) (x : coherentRealization.obj S) :
    component ((constantParameterIso (S := S) A).inv) x = 𝟙 A := by
  let e : A ≅ A := (evaluate x).mapIso (constantParameterIso (S := S) A)
  have h : e.hom = 𝟙 A := markedConstantRestriction_component (collapse S) A x
  have h' := e.inv_hom_id
  rw [h, Category.comp_id] at h'
  exact h'

private def pointParameterProjection (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :=
  (stId basePoint).map (collapseFirst A X) ≫ pointParameterComparison A

private theorem normalizedPointProjection_eq (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    normalizedPointProjection A X = baseChangeUnitToPoint ((markedAttachmentProduct A).obj X) ≫
      (restrict (collapse S)).map (pointParameterProjection A X) ≫ (constantParameterIso (S := S) A).inv := by
  unfold normalizedPointProjection
  rw [← Category.assoc, first_parameterComparison_through_point, Category.assoc]
  rfl

private def pointParameterProjectionViaPushforward (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :=
  (stId basePoint).map
      ((Over.map (sharp.map (straighteningToPoint S))).map ((markedAttachmentProductPushforwardIso p A).hom.app X) ≫
        collapseFirst A ((basePush p).obj X)) ≫ pointParameterComparison A

private theorem pastePointProjection {C D E F : Type*} [Category C] [Category D]
    [Category E] [Category F] (Q : C ⥤ D) (L : D ⥤ E) (R : E ⥤ F) {X Y : C}
    {X' Y' : F} {A : D} {B : E} {B' : F} (t : X ⟶ Y) (f : X' ⟶ Y')
    (u : X' ⟶ R.obj (L.obj (Q.obj X))) (v : Y' ⟶ R.obj (L.obj (Q.obj Y)))
    (a : Q.obj Y ⟶ A) (b : L.obj A ⟶ B) (c : R.obj B ⟶ B')
    (hu : f ≫ v = u ≫ R.map (L.map (Q.map t))) :
    f ≫ v ≫ R.map (L.map a ≫ b) ≫ c =
      u ≫ R.map (L.map (Q.map t ≫ a) ≫ b) ≫ c := by
  rw [← Category.assoc f, hu, Category.assoc, ← Category.assoc (R.map (L.map (Q.map t))),
    ← R.map_comp, ← Category.assoc (L.map (Q.map t)), ← L.map_comp]

private theorem markedPushforwardPointProjection_eq (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedPushforwardPointProjection p A X =
      baseChangeUnitToPoint ((basePush p).obj ((markedAttachmentProduct A).obj X)) ≫
        (restrict (collapse S)).map (pointParameterProjectionViaPushforward p A X) ≫
        (constantParameterIso (S := S) A).inv := by
  let t := (markedAttachmentProductPushforwardIso p A).hom.app X
  let Q := Over.map (sharp.map (straighteningToPoint S))
  let L := stId basePoint
  let R := restrict (collapse S)
  let Y := (basePush p).obj ((markedAttachmentProduct A).obj X)
  let Z := (markedAttachmentProduct A).obj ((basePush p).obj X)
  let W := (basePush p).obj X
  let f := (stId S).map t
  let u := baseChangeUnitToPoint Y
  let v := baseChangeUnitToPoint Z
  let a := collapseFirst A W
  let b := pointParameterComparison A
  let c := (constantParameterIso (S := S) A).inv
  have hu : f ≫ v = u ≫ R.map (L.map (Q.map t)) :=
    markedBaseChangeUnit_natural (straighteningToPoint S) (collapse S) (𝟙 _) (𝟙 _)
      (Category.id_comp (collapse S)).symm t
  change f ≫ normalizedPointProjection A W = u ≫ R.map (L.map (Q.map t ≫ a) ≫ b) ≫ c
  have hn : normalizedPointProjection A W = v ≫ R.map (L.map a ≫ b) ≫ c :=
    normalizedPointProjection_eq A W
  exact (congrArg (f ≫ ·) hn).trans (pastePointProjection Q L R t f u v a b c hu)

/-- After the exact point pushforward comparison the two point-parameter
paths send the original parameter to the same marked point diagram. -/
private theorem pointParameterProjectionViaPushforward_comp (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (stId basePoint).map ((collapsePushforwardIso p).hom.app ((markedAttachmentProduct A).obj X)) ≫
      pointParameterProjectionViaPushforward p A X = pointParameterProjection A X := by
  unfold pointParameterProjectionViaPushforward pointParameterProjection
  rw [← Category.assoc, ← (stId basePoint).map_comp, collapseFirst_pushforward]

end
end HigherToposTheory
