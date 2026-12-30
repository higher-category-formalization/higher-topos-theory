module

public import HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningTensorComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtensionProjections
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {T S : SSet.{u}} (p : T ⟶ S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private theorem markedOriginalSharpScalarIso_fst (A : MarkedSSet.{u})
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    (markedOriginalSharpScalarIso A F).hom ≫ Limits.prod.fst =
      markedScalarDiagramFst F A ≫ (constantParameterIso (S := S) A).hom := by
  unfold markedOriginalSharpScalarIso
  change (scalarConstantProductIso A F).hom ≫
      Limits.prod.map (constantParameterIso (S := S) A).hom (𝟙 F) ≫ Limits.prod.fst = _
  rw [Limits.prod.map_fst, ← Category.assoc, scalarConstantProductIso_fst]

/-- The first projection of the original scalar comparison is the
point-straightening parameter map on the original first projection. -/
private theorem markedStraighteningScalarComparison_fst (A : MarkedSSet.{u})
    (X : MarkedSSetOver S) :
    markedStraighteningScalarComparison A X ≫ markedScalarDiagramFst ((stId S).obj X) A =
      first A X ≫ parameterComparison A ≫ (constantParameterIso (S := S) A).inv := by
  let e := markedOriginalSharpScalarIso A ((stId S).obj X)
  let f := markedScalarDiagramFst ((stId S).obj X) A
  let c := constantParameterIso (S := S) A
  have h : e.inv ≫ f = Limits.prod.fst ≫ c.inv := by
    apply (cancel_mono c.hom).1
    rw [Category.assoc, ← markedOriginalSharpScalarIso_fst A ((stId S).obj X),
      Iso.inv_hom_id_assoc, Category.assoc, c.inv_hom_id, Category.comp_id]
  have h' : markedStraighteningTensorComparison A X ≫ Limits.prod.fst =
      first A X ≫ parameterComparison A := Limits.prod.lift_fst _ _
  change (markedStraighteningTensorComparison A X ≫ e.inv) ≫ f = _
  rw [Category.assoc, h, ← Category.assoc, h', Category.assoc]

private theorem markedScalarChangeViaLocal_fst (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X ≫ markedScalarDiagramFst ((baseExtend p).obj ((stId T).obj X)) A =
      (stId S).map ((markedAttachmentProductPushforwardIso p A).inv.app X) ≫
        (realizedMarkedStraighteningLeftChange p).hom.app ((markedAttachmentProduct A).obj X) ≫
        (baseExtend p).map (first A X ≫ parameterComparison A ≫ (constantParameterIso (S := T) A).inv) ≫
        markedConstantExtendMap (coherentRealization.map p) A := by
  let L := baseExtend p
  unfold markedScalarChangeViaLocal
  simp only [Category.assoc]
  rw [markedScalarExtend_fst, ← Category.assoc (L.map (markedStraighteningScalarComparison A X)),
    ← L.map_comp, markedStraighteningScalarComparison_fst]

private theorem markedScalarChangeViaGlobal_fst (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaGlobal p A X ≫ markedScalarDiagramFst ((baseExtend p).obj ((stId T).obj X)) A =
      first A ((basePush p).obj X) ≫ parameterComparison A ≫ (constantParameterIso (S := S) A).inv := by
  unfold markedScalarChangeViaGlobal
  rw [Category.assoc, originalScalarMap_fst, markedStraighteningScalarComparison_fst]

/-- The exact marked tensor comparison across base change is determined
by its first projection through the original straightening over the point. -/
private theorem markedScalarChange_iff_pointParameter (A : MarkedSSet.{u}) (X : MarkedSSetOver T) :
    markedScalarChangeViaLocal p A X = markedScalarChangeViaGlobal p A X ↔
      (stId S).map ((markedAttachmentProductPushforwardIso p A).inv.app X) ≫
        (realizedMarkedStraighteningLeftChange p).hom.app ((markedAttachmentProduct A).obj X) ≫
        (baseExtend p).map (first A X ≫ parameterComparison A ≫ (constantParameterIso (S := T) A).inv) ≫
        markedConstantExtendMap (coherentRealization.map p) A =
      first A ((basePush p).obj X) ≫ parameterComparison A ≫ (constantParameterIso (S := S) A).inv := by
  let L := baseExtend p
  let Y := L.obj ((stId T).obj X)
  let q := markedScalarDiagramFst Y A
  constructor
  · intro h
    exact (markedScalarChangeViaLocal_fst p A X).symm.trans
      ((congrArg (· ≫ q) h).trans (markedScalarChangeViaGlobal_fst p A X))
  · intro h
    apply BinaryFan.IsLimit.hom_ext (markedScalarDiagramBinaryFanIsLimit Y A)
    · change markedScalarChangeViaLocal p A X ≫ q = markedScalarChangeViaGlobal p A X ≫ q
      exact (markedScalarChangeViaLocal_fst p A X).trans (h.trans (markedScalarChangeViaGlobal_fst p A X).symm)
    · exact markedScalarChange_projection p A X

end
end HigherToposTheory
