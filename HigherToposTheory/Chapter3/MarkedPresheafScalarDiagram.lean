module

public import HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}
  (A : MarkedSSet.{u}) (F : MarkedSimplicialPresheafDiagram B)

private def scalarAction (x y : B) :
    sharpHom x y ⊗ (A ⊗ F.value y) ⟶ A ⊗ F.value x :=
  lift (snd _ _ ≫ fst _ _) (sharpHom x y ◁ snd A (F.value y) ≫ F.action x y)

private theorem scalarAction_id (x : B) :
    (λ_ (A ⊗ F.value x)).inv ≫ sharpId x ▷ (A ⊗ F.value x) ≫ scalarAction A F x x = 𝟙 _ := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨a, v⟩
  have h := ConcreteCategory.congr_hom
    ((NatTrans.congr_app (congrArg MarkedSSet.Hom.hom (action_id_marked F x)) d)) v
  change (F.action x x).hom.app d ((sharpId x).hom.app d PUnit.unit, v) = v at h
  change (a, (F.action x x).hom.app d ((sharpId x).hom.app d PUnit.unit, v)) = (a, v)
  exact Prod.ext rfl h

private theorem scalarAction_comp (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (A ⊗ F.value z)).inv ≫
      sharpComp x y z ▷ (A ⊗ F.value z) ≫ scalarAction A F x z =
    sharpHom x y ◁ scalarAction A F y z ≫ scalarAction A F x y := by
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, a, v⟩
  let s : ((sharpHom x y ⊗ (sharpHom y z ⊗ F.value z)).obj.obj d) := ⟨f, g, v⟩
  have h := ConcreteCategory.congr_hom
    ((NatTrans.congr_app (congrArg MarkedSSet.Hom.hom (action_comp_marked F x y z)) d)) s
  change (F.action x z).hom.app d ((sharpComp x y z).hom.app d (f, g), v) =
    (F.action x y).hom.app d (f, (F.action y z).hom.app d (g, v)) at h
  change (a, (F.action x z).hom.app d ((sharpComp x y z).hom.app d (f, g), v)) =
    (a, (F.action x y).hom.app d (f, (F.action y z).hom.app d (g, v)))
  exact Prod.ext rfl h

/-- The original marked diagram tensored with a marked parameter by pointwise
product, where the old labels act on the original diagram factor. -/
def markedScalarDiagram : MarkedSimplicialPresheafDiagram B :=
  diagramOfMarkedActions (fun x ↦ A ⊗ F.value x) (scalarAction A F)
    (scalarAction_id A F) (scalarAction_comp A F)

/-- The canonical marked value isomorphism of the scalar diagram. -/
def markedScalarDiagramValueIso (x : B) :
    (markedScalarDiagram A F).value x ≅ A ⊗ F.value x := Iso.refl _

/-- The projection to the original diagram on the second marked factor. -/
def markedScalarDiagramProjection : markedScalarDiagram A F ⟶ F :=
  ofMarkedComponents (fun x ↦ snd A (F.value x)) (fun x y ↦ by
    have h := diagramOfMarkedActions_action (fun z ↦ A ⊗ F.value z) (scalarAction A F)
      (scalarAction_id A F) (scalarAction_comp A F) x y
    change (markedScalarDiagram A F).action x y = scalarAction A F x y at h
    exact (congrArg (· ≫ snd A (F.value x)) h).trans (lift_snd _ _))

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
