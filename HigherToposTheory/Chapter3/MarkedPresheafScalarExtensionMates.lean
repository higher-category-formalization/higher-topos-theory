module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedPresheafScalarExtension
import all HigherToposTheory.Chapter3.MarkedPresheafScalarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (A : MarkedSSet.{u})

/-- Tensoring the precomposition comparison with the actual
constant marked parameter commutes with transposing it along the
original marked extension–restriction adjunction. -/
private theorem markedScalarExtend_homEquiv {G : MarkedSimplicialPresheafDiagram B}
    {H : MarkedSimplicialPresheafDiagram D} (f : (extend i).obj G ⟶ H) :
    (extendAdjunction i).homEquiv ((markedScalarFunctor A).obj G) ((markedScalarFunctor A).obj H)
      ((markedScalarExtend i A).app G ≫ (markedScalarFunctor A).map f) =
    (markedScalarFunctor A).map ((extendAdjunction i).homEquiv _ _ f) ≫
      (markedScalarRestrictIso i A H).hom := by
  let d := extendAdjunction i
  let R := restrict i
  rw [d.homEquiv_naturality_right]
  change d.homEquiv _ _ ((d.homEquiv _ _).symm (scalarExtendMate i A G)) ≫ R.map (markedScalarMap A f) = _
  rw [Equiv.apply_symm_apply]
  unfold scalarExtendMate
  have w := (markedScalarRestrictIso_hom_natural i A ((extend i).obj G) f).symm
  have h : markedScalarMap A (d.unit.app G) ≫ markedScalarMap A (R.map f) =
      markedScalarMap A (d.homEquiv _ _ f) := (markedScalarMap_comp A _ _).symm
  rw [Category.assoc, w, ← Category.assoc, h]
  rfl

/-- The two original marked restrictions commute with the original
marked scalar, with matching identity maps on the actual coefficients. -/
private theorem markedScalarRestrictIso_composition {A' : SmallSimplicialCategory.{u}} (j : A' ⟶ B)
    (F : MarkedSimplicialPresheafDiagram D) :
    (markedScalarRestrictIso (j ≫ i) A F).hom ≫
        (markedRestrictionCompositionIso i j).hom.app (markedScalarDiagram A F) =
      markedScalarMap A ((markedRestrictionCompositionIso i j).hom.app F) ≫
        (markedScalarRestrictIso j A ((restrict i).obj F)).hom ≫
        (restrict j).map (markedScalarRestrictIso i A F).hom := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp, E.map_comp]
  change component (markedScalarRestrictIso (j ≫ i) A F).hom x ≫
      component ((markedRestrictionCompositionIso i j).hom.app (markedScalarDiagram A F)) x =
    component (markedScalarMap A ((markedRestrictionCompositionIso i j).hom.app F)) x ≫
      component (markedScalarRestrictIso j A ((restrict i).obj F)).hom x ≫
      component ((restrict j).map (markedScalarRestrictIso i A F).hom) x
  rw [markedScalarRestrictIso_hom_component, markedRestrictionCompositionIso_component,
    markedScalarMap_component, markedRestrictionCompositionIso_component,
    markedScalarRestrictIso_hom_component, markedRestrict_component, markedScalarRestrictIso_hom_component]
  let V := F.value (i.obj (j.obj x))
  change 𝟙 (A ⊗ V) ≫ 𝟙 (A ⊗ V) = (A ◁ 𝟙 V) ≫ 𝟙 (A ⊗ V) ≫ 𝟙 (A ⊗ V)
  simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
