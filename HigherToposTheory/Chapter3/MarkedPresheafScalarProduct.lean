module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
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

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

private theorem markedScalarAction (A : MarkedSSet.{u}) (x y : B) :
    (markedScalarDiagram A F).action x y = scalarAction A F x y :=
  diagramOfMarkedActions_action (fun z ↦ A ⊗ F.value z) (scalarAction A F)
    (scalarAction_id A F) (scalarAction_comp A F) x y

/-- The map of marked scalar diagrams induced by an actual marked parameter map. -/
def markedScalarDiagramMapParameter {A A' : MarkedSSet.{u}} (f : A ⟶ A') :
    markedScalarDiagram A F ⟶ markedScalarDiagram A' F :=
  ofMarkedComponents (fun x ↦ f ▷ F.value x) (fun x y ↦ by
    rw [markedScalarAction, markedScalarAction]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨k, a, v⟩
    rfl)

private theorem markedScalarDiagramMapParameter_component {A A' : MarkedSSet.{u}} (f : A ⟶ A')
    (x : B) :
    component (markedScalarDiagramMapParameter F f) x = f ▷ F.value x :=
  component_ofMarkedComponents _ _ x

variable (A : MarkedSSet.{u})

private theorem constantMarkedAction (x y : B) :
    (constant A : MarkedSimplicialPresheafDiagram B).action x y = snd (sharpHom x y) A := by
  apply MarkedSSet.hom_ext
  rw [action_hom]
  change (constantPresheaf A).action x y = snd (x ⟶[SSet.{u}] y) A.obj
  rw [SimplicialPresheaf.ofAction_action]

private def markedScalarDiagramFst : markedScalarDiagram A F ⟶ constant A :=
  ofMarkedComponents (fun x ↦ fst A (F.value x)) (fun x y ↦ by
    rw [markedScalarAction, constantMarkedAction]
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨k, a, v⟩
    rfl)

private theorem markedScalarDiagramFst_component (x : B) :
    component (markedScalarDiagramFst F A) x = fst A (F.value x) :=
  component_ofMarkedComponents _ _ x

private theorem markedScalarDiagramProjection_component (x : B) :
    component (markedScalarDiagramProjection A F) x = snd A (F.value x) :=
  component_ofMarkedComponents _ _ x

private def markedScalarDiagramLift {X : MarkedSimplicialPresheafDiagram B}
    (f : X ⟶ constant A) (g : X ⟶ F) : X ⟶ markedScalarDiagram A F :=
  ofMarkedComponents (fun x ↦ lift (component f x) (component g x)) (fun x y ↦ by
    rw [markedScalarAction]
    apply CartesianMonoidalCategory.hom_ext
    · have h := marked_component_action f x y
      rw [constantMarkedAction] at h
      rw [Category.assoc, lift_fst, Category.assoc, scalarAction, lift_fst, ← Category.assoc, whiskerLeft_snd]
      rw [Category.assoc, lift_fst]
      exact h.trans (whiskerLeft_snd _ _)
    · have h := marked_component_action g x y
      rw [Category.assoc, lift_snd, Category.assoc, scalarAction, lift_snd, ← Category.assoc, ← whiskerLeft_comp]
      rw [lift_snd]
      exact h)

private theorem markedScalarDiagramLift_component {X : MarkedSimplicialPresheafDiagram B}
    (f : X ⟶ constant A) (g : X ⟶ F) (x : B) :
    component (markedScalarDiagramLift F A f g) x = lift (component f x) (component g x) :=
  component_ofMarkedComponents _ _ x

private def markedScalarDiagramBinaryFan : BinaryFan (constant A : MarkedSimplicialPresheafDiagram B) F :=
  BinaryFan.mk (markedScalarDiagramFst F A) (markedScalarDiagramProjection A F)

private def markedScalarDiagramBinaryFanIsLimit : IsLimit (markedScalarDiagramBinaryFan F A) := by
  refine BinaryFan.IsLimit.mk _ (markedScalarDiagramLift F A) ?_ ?_ ?_
  · intro X f g
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (markedScalarDiagramLift F A f g ≫ markedScalarDiagramFst F A) = E.map f
    rw [E.map_comp]
    change component (markedScalarDiagramLift F A f g) x ≫
      component (markedScalarDiagramFst F A) x = component f x
    rw [markedScalarDiagramLift_component, markedScalarDiagramFst_component]
    exact lift_fst (show X.value x ⟶ A from component f x) (component g x)
  · intro X f g
    apply marked_component_ext
    intro x
    let E := evaluate x
    change E.map (markedScalarDiagramLift F A f g ≫ markedScalarDiagramProjection A F) = E.map g
    rw [E.map_comp]
    change component (markedScalarDiagramLift F A f g) x ≫
      component (markedScalarDiagramProjection A F) x = component g x
    rw [markedScalarDiagramLift_component, markedScalarDiagramProjection_component]
    exact lift_snd (show X.value x ⟶ A from component f x) (component g x)
  · intro X f g m hm hn
    apply marked_component_ext
    intro x
    let E := evaluate x
    change component m x = component (markedScalarDiagramLift F A f g) x
    rw [markedScalarDiagramLift_component]
    apply CartesianMonoidalCategory.hom_ext
    · have h := congrArg E.map hm
      change E.map (m ≫ markedScalarDiagramFst F A) = E.map f at h
      rw [E.map_comp] at h
      change component m x ≫ component (markedScalarDiagramFst F A) x = component f x at h
      rw [markedScalarDiagramFst_component] at h
      exact h.trans (lift_fst _ _).symm
    · have h := congrArg E.map hn
      change E.map (m ≫ markedScalarDiagramProjection A F) = E.map g at h
      rw [E.map_comp] at h
      change component m x ≫ component (markedScalarDiagramProjection A F) x = component g x at h
      rw [markedScalarDiagramProjection_component] at h
      exact h.trans (lift_snd _ _).symm

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
