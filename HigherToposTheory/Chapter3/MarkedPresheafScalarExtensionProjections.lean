module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D)
  (A : MarkedSSet.{u}) (X : MarkedSimplicialPresheafDiagram B)

/-- The map from the left extension of the constant marked parameter to
the same parameter, defined by the original restriction comparison. -/
private def markedConstantExtendMap :
    (extend i).obj (constant A) ⟶ constant A := by
  exact ((extendAdjunction i).homEquiv _ _).symm (markedConstantRestriction i A)

private theorem markedScalarRestrictIso_projection (Y : MarkedSimplicialPresheafDiagram D) :
    (markedScalarRestrictIso i A Y).hom ≫ (restrict i).map (markedScalarDiagramProjection A Y) =
      markedScalarDiagramProjection A ((restrict i).obj Y) :=
  BinaryFan.IsLimit.lift_snd (restrictedScalarLimit i A Y) _ _

private theorem markedScalarRestrictIso_fst (Y : MarkedSimplicialPresheafDiagram D) :
    (markedScalarRestrictIso i A Y).hom ≫ (restrict i).map (markedScalarDiagramFst Y A) =
      markedScalarDiagramFst ((restrict i).obj Y) A ≫ markedConstantRestriction i A :=
  BinaryFan.IsLimit.lift_fst (restrictedScalarLimit i A Y) _ _

private theorem originalScalarMap_projection {C : SmallSimplicialCategory.{u}} (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram C} (f : F ⟶ G) :
    markedScalarMap A f ≫ markedScalarDiagramProjection A G = markedScalarDiagramProjection A F ≫ f := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap A f) x ≫ component (markedScalarDiagramProjection A G) x =
    component (markedScalarDiagramProjection A F) x ≫ component f x
  rw [markedScalarMap_component, markedScalarDiagramProjection_component, markedScalarDiagramProjection_component]
  exact whiskerLeft_snd _ _

private theorem originalScalarMap_fst {C : SmallSimplicialCategory.{u}} (A : MarkedSSet.{u})
    {F G : MarkedSimplicialPresheafDiagram C} (f : F ⟶ G) :
    markedScalarMap A f ≫ markedScalarDiagramFst G A = markedScalarDiagramFst F A := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedScalarMap A f) x ≫ component (markedScalarDiagramFst G A) x =
    component (markedScalarDiagramFst F A) x
  rw [markedScalarMap_component, markedScalarDiagramFst_component, markedScalarDiagramFst_component]
  exact whiskerLeft_fst _ _

private theorem markedScalarExtend_projection :
    (markedScalarExtend i A).app X ≫ markedScalarDiagramProjection A ((extend i).obj X) =
      (extend i).map (markedScalarDiagramProjection A X) := by
  let L := extend i
  let R := restrict i
  let a := extendAdjunction i
  let v := markedScalarDiagramProjection A X
  let d := markedScalarDiagramProjection A (L.obj X)
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_right]
  change a.homEquiv _ _ ((a.homEquiv _ _).symm (scalarExtendMate i A X)) ≫ R.map d =
    a.homEquiv _ _ (L.map v)
  rw [Equiv.apply_symm_apply, scalarExtendMate, Category.assoc, markedScalarRestrictIso_projection,
    originalScalarMap_projection, Adjunction.homEquiv_unit]
  exact a.unit.naturality v

private theorem markedScalarExtend_fst :
    (markedScalarExtend i A).app X ≫ markedScalarDiagramFst ((extend i).obj X) A =
      (extend i).map (markedScalarDiagramFst X A) ≫ markedConstantExtendMap i A := by
  let L := extend i
  let R := restrict i
  let a := extendAdjunction i
  let v := markedScalarDiagramFst X A
  let d := markedScalarDiagramFst (L.obj X) A
  apply (a.homEquiv _ _).injective
  rw [a.homEquiv_naturality_right, a.homEquiv_naturality_left]
  change a.homEquiv _ _ ((a.homEquiv _ _).symm (scalarExtendMate i A X)) ≫ R.map d =
    v ≫ a.homEquiv _ _ ((a.homEquiv _ _).symm (markedConstantRestriction i A))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, scalarExtendMate,
    Category.assoc, markedScalarRestrictIso_fst, ← Category.assoc]
  exact congrArg (· ≫ markedConstantRestriction i A) (originalScalarMap_fst A (a.unit.app X))

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
