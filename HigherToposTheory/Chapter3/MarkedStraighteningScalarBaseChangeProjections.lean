module

public import HigherToposTheory.Chapter3.MarkedAttachmentProductBaseChange
public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalPullbackMate
public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedAttachmentProductBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private abbrev stId (S : SSet.{u}) :=
  coherentMarkedStraighteningFunctor (𝟙 (coherentRealization.obj S))

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

variable {T S : SSet.{u}}

private def markedStraighteningScalarComparison (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    (stId S).obj ((markedAttachmentProduct A).obj X) ⟶ markedScalarDiagram A ((stId S).obj X) :=
  markedStraighteningTensorComparison A X ≫ (markedOriginalSharpScalarIso A ((stId S).obj X)).inv

private theorem markedOriginalSharpScalarIso_snd (A : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    (markedOriginalSharpScalarIso A F).hom ≫ Limits.prod.snd = markedScalarDiagramProjection A F := by
  unfold markedOriginalSharpScalarIso
  change (scalarConstantProductIso A F).hom ≫
      Limits.prod.map (constantParameterIso (S := S) A).hom (𝟙 F) ≫ Limits.prod.snd = _
  rw [Limits.prod.map_snd, Category.comp_id, scalarConstantProductIso_snd]

private theorem markedStraighteningScalarComparison_projection (A : MarkedSSet.{u}) (X : MarkedSSetOver S) :
    markedStraighteningScalarComparison A X ≫ markedScalarDiagramProjection A ((stId S).obj X) =
      (stId S).map (second A X) := by
  unfold markedStraighteningScalarComparison
  rw [Category.assoc, ← markedOriginalSharpScalarIso_snd, Iso.inv_hom_id_assoc]
  exact Limits.prod.lift_snd _ _

variable (p : T ⟶ S)

private def realizedMarkedStraighteningLeftChange :
    Over.map (sharp.map p) ⋙ stId S ≅ stId T ⋙ extend (coherentRealization.map p) :=
  coherentMarkedStraighteningPullbackLeftIso p (coherentRealization.map p) (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

private abbrev basePush := Over.map (sharp.map p)
private abbrev baseExtend := extend (coherentRealization.map p)

private def markedScalarChangeViaLocal (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (stId S).obj ((markedAttachmentProduct A).obj ((basePush p).obj X)) ⟶
      markedScalarDiagram A ((baseExtend p).obj ((stId T).obj X)) :=
  (stId S).map ((markedAttachmentProductPushforwardIso p A).inv.app X) ≫
    (realizedMarkedStraighteningLeftChange p).hom.app ((markedAttachmentProduct A).obj X) ≫
    (baseExtend p).map (markedStraighteningScalarComparison A X) ≫
    (markedScalarExtend (coherentRealization.map p) A).app ((stId T).obj X)

private def markedScalarChangeViaGlobal (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (stId S).obj ((markedAttachmentProduct A).obj ((basePush p).obj X)) ⟶
      markedScalarDiagram A ((baseExtend p).obj ((stId T).obj X)) :=
  markedStraighteningScalarComparison A ((basePush p).obj X) ≫
    markedScalarMap A ((realizedMarkedStraighteningLeftChange p).hom.app X)

private theorem markedAttachmentProductPushforwardIso_inv_second (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    (markedAttachmentProductPushforwardIso p A).inv.app X ≫ (basePush p).map (second A X) =
      second A ((basePush p).obj X) := by
  rw [← markedAttachmentProductPushforwardIso_second p, Iso.inv_hom_id_app_assoc]

private theorem markedScalarChangeViaLocal_projection (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X ≫ markedScalarDiagramProjection A ((baseExtend p).obj ((stId T).obj X)) =
      (stId S).map (second A ((basePush p).obj X)) ≫ (realizedMarkedStraighteningLeftChange p).hom.app X := by
  let R := basePush p
  let L := baseExtend p
  let e := realizedMarkedStraighteningLeftChange p
  let v := (markedAttachmentProductPushforwardIso p A).inv.app X
  let s := second A X
  have h : e.hom.app ((markedAttachmentProduct A).obj X) ≫ L.map ((stId T).map s) =
      (stId S).map (R.map s) ≫ e.hom.app X :=
    (e.hom.naturality s).symm
  unfold markedScalarChangeViaLocal
  simp only [Category.assoc]
  rw [markedScalarExtend_projection, ← L.map_comp, markedStraighteningScalarComparison_projection]
  change (stId S).map v ≫ e.hom.app ((markedAttachmentProduct A).obj X) ≫ L.map ((stId T).map s) =
    (stId S).map (second A (R.obj X)) ≫ e.hom.app X
  calc
    _ = (stId S).map v ≫ ((stId S).map (R.map s) ≫ e.hom.app X) := congrArg ((stId S).map v ≫ ·) h
    _ = _ := by
      rw [← Category.assoc, ← (stId S).map_comp, markedAttachmentProductPushforwardIso_inv_second]

private theorem markedScalarChangeViaGlobal_projection (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaGlobal p A X ≫ markedScalarDiagramProjection A ((baseExtend p).obj ((stId T).obj X)) =
      (stId S).map (second A ((basePush p).obj X)) ≫ (realizedMarkedStraighteningLeftChange p).hom.app X := by
  unfold markedScalarChangeViaGlobal
  rw [Category.assoc, scalarMap_snd, ← Category.assoc, markedStraighteningScalarComparison_projection]

/-- Both actual composites for tensor comparison under base change
preserve the original second projection. -/
private theorem markedScalarChange_projection (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X ≫ markedScalarDiagramProjection A ((baseExtend p).obj ((stId T).obj X)) =
      markedScalarChangeViaGlobal p A X ≫ markedScalarDiagramProjection A ((baseExtend p).obj ((stId T).obj X)) :=
  (markedScalarChangeViaLocal_projection p A X).trans (markedScalarChangeViaGlobal_projection p A X).symm

end
end HigherToposTheory
