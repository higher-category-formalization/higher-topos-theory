module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
public import HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedEvaluationFree
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (b : B) (A M : MarkedSSet.{u})

private def scalarFreeEvaluationSwap (x : B) :
    A ⊗ (sharpHom x b ⊗ M) ≅ sharpHom x b ⊗ (A ⊗ M) :=
  (α_ A (sharpHom x b) M).symm ≪≫ tensorIso (β_ A (sharpHom x b)) (Iso.refl M) ≪≫
    α_ (sharpHom x b) A M

private def scalarFreeEvaluationHom :
    markedScalarDiagram A ((freeMarkedEvaluation b).obj M) ⟶ (freeMarkedEvaluation b).obj (A ⊗ M) :=
  ofMarkedComponents (fun x ↦ (scalarFreeEvaluationSwap b A M x).hom) (fun x y ↦ by
    change (markedScalarDiagram A (freeMarkedDiagram b M)).action x y ≫
        (scalarFreeEvaluationSwap b A M x).hom =
      sharpHom x y ◁ (scalarFreeEvaluationSwap b A M y).hom ≫ (freeMarkedDiagram b (A ⊗ M)).action x y
    rw [markedScalarAction, scalarAction, freeMarkedDiagram_action, freeMarkedDiagram_action, freeAction,
      freeAction]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, a, g, m⟩
    rfl)

/-- A marked parameter times an original free marked diagram is the
original free marked diagram on the product parameter and coefficient. -/
def markedScalarFreeEvaluationIso :
    markedScalarDiagram A ((freeMarkedEvaluation b).obj M) ≅ (freeMarkedEvaluation b).obj (A ⊗ M) := by
  let f := scalarFreeEvaluationHom b A M
  have hf : IsIso f := isIso_of_markedComponents f (fun x ↦ by
    change IsIso (component (scalarFreeEvaluationHom b A M) x)
    rw [scalarFreeEvaluationHom, component_ofMarkedComponents]
    exact (scalarFreeEvaluationSwap b A M x).isIso_hom)
  exact asIso f

/-- The parameter map on an actual scalar-free diagram is transported
to the free map on the actual product of the parameter with the coefficient. -/
theorem markedScalarFreeEvaluationIso_naturality {A' : MarkedSSet.{u}} (f : A ⟶ A') :
    markedScalarDiagramMapParameter ((freeMarkedEvaluation b).obj M) f ≫
      (markedScalarFreeEvaluationIso b A' M).hom =
    (markedScalarFreeEvaluationIso b A M).hom ≫ (freeMarkedEvaluation b).map (f ▷ M) := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  let L := freeMarkedEvaluation b
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarDiagramMapParameter (L.obj M) f) x ≫
      component (scalarFreeEvaluationHom b A' M) x =
    component (scalarFreeEvaluationHom b A M) x ≫ component (L.map (f ▷ M)) x
  have h := freeMarkedEvaluation_map_component b x (f ▷ M)
  change component (L.map (f ▷ M)) x ≫ 𝟙 _ = 𝟙 _ ≫ sharpHom x b ◁ (f ▷ M) at h
  rw [Category.comp_id, Category.id_comp] at h
  rw [markedScalarDiagramMapParameter_component, scalarFreeEvaluationHom, component_ofMarkedComponents,
    scalarFreeEvaluationHom, component_ofMarkedComponents, h]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, g, m⟩
  rfl

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
