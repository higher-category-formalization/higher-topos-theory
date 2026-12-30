module

public import HigherToposTheory.Chapter3.MarkedEvaluationCotensor
public import HigherToposTheory.Chapter3.SharpRightAnodyne
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
import all HigherToposTheory.Chapter3.MarkedMappingSpaces
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)

private abbrev coreValue (V : MarkedSSet.{u}) : MarkedSSet.{u} := sharp.obj (markedCore V : SSet.{u})

private def coreInclusion (V : MarkedSSet.{u}) : coreValue V ⟶ V :=
  (sharpHomEquivMarkedCore _ V).symm (𝟙 _)

private theorem coreInclusion_hom (V : MarkedSSet.{u}) :
    (coreInclusion V).hom = (markedCore V).ι :=
  Category.id_comp _

private instance (V : MarkedSSet.{u}) : Mono (coreInclusion V) := by
  constructor
  intro X f g h
  apply MarkedSSet.hom_ext
  apply (cancel_mono (markedCore V).ι).1
  exact congrArg MarkedSSet.Hom.hom h

private def sharpProductToProduct (U V : SSet.{u}) :
    sharp.obj (U ⊗ V) ⟶ sharp.obj U ⊗ sharp.obj V where
  hom := 𝟙 (U ⊗ V)
  map_mem {_} _ := (mem_tensorObj_marked_iff _ _ _).2 ⟨trivial, trivial⟩

private def productToSharpProduct (U V : SSet.{u}) :
    sharp.obj U ⊗ sharp.obj V ⟶ sharp.obj (U ⊗ V) :=
  ⟨𝟙 (U ⊗ V), fun _ ↦ trivial⟩

private def coreActionInput (x y : B) :
    sharp.obj ((x ⟶[SSet.{u}] y) ⊗ (markedCore (F.value y) : SSet.{u})) ⟶ F.value x :=
  sharpProductToProduct (x ⟶[SSet.{u}] y) (markedCore (F.value y)) ≫
    sharpHom x y ◁ coreInclusion (F.value y) ≫ F.action x y

private def coreMarkedAction (x y : B) :
    sharpHom x y ⊗ coreValue (F.value y) ⟶ coreValue (F.value x) :=
  productToSharpProduct (x ⟶[SSet.{u}] y) (markedCore (F.value y)) ≫
    sharp.map (sharpHomEquivMarkedCore _ _ (coreActionInput F x y))

private theorem coreMarkedAction_inclusion (x y : B) :
    coreMarkedAction F x y ≫ coreInclusion (F.value x) =
      sharpHom x y ◁ coreInclusion (F.value y) ≫ F.action x y := by
  apply MarkedSSet.hom_ext
  let H := coreActionInput F x y
  have hh := (sharpHomEquivMarkedCore _ (F.value x)).symm_apply_apply H
  have h := congrArg MarkedSSet.Hom.hom hh
  change ((sharpHomEquivMarkedCore _ _ H) ≫ (markedCore (F.value x)).ι) = H.hom at h
  change (𝟙 _ ≫ sharpHomEquivMarkedCore _ _ H) ≫ (𝟙 _ ≫ (markedCore (F.value x)).ι) =
    (sharpHom x y ◁ coreInclusion (F.value y) ≫ F.action x y).hom
  rw [Category.id_comp, Category.id_comp, h]
  change (𝟙 _ ≫ (sharpHom x y ◁ coreInclusion (F.value y) ≫ F.action x y).hom) = _
  exact Category.id_comp _

private theorem coreMarkedAction_id (x : B) :
    (λ_ (coreValue (F.value x))).inv ≫ sharpId x ▷ coreValue (F.value x) ≫ coreMarkedAction F x x = 𝟙 _ := by
  apply (cancel_mono (coreInclusion (F.value x))).1
  simp only [Category.assoc, coreMarkedAction_inclusion, Category.id_comp]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro w
  have h := congrArg (fun m : F.value x ⟶ F.value x ↦ m.hom.app d ((coreInclusion (F.value x)).hom.app d w))
    (action_id_marked F x)
  exact h

private theorem coreMarkedAction_comp (x y z : B) :
    (α_ (sharpHom x y) (sharpHom y z) (coreValue (F.value z))).inv ≫
        sharpComp x y z ▷ coreValue (F.value z) ≫ coreMarkedAction F x z =
      sharpHom x y ◁ coreMarkedAction F y z ≫ coreMarkedAction F x y := by
  apply (cancel_mono (coreInclusion (F.value x))).1
  simp only [Category.assoc, coreMarkedAction_inclusion, ← MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  apply MarkedSSet.hom_ext
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, w⟩
  let z' := (coreInclusion (F.value z)).hom.app d w
  exact congrArg (fun m ↦ m.hom.app d (f,g,z')) (action_comp_marked F x y z)

/-- The sharp marked cores of the actual marked diagram form a
subdiagram under the original enriched label actions. -/
def markedCoreDiagram : MarkedSimplicialPresheafDiagram B :=
  diagramOfMarkedActions (fun x ↦ coreValue (F.value x)) (coreMarkedAction F)
    (coreMarkedAction_id F) (coreMarkedAction_comp F)

/-- Inclusion of the actual original marked cores, with exactly the
original label action. -/
def markedCoreDiagramInclusion : markedCoreDiagram F ⟶ F :=
  ofMarkedComponents (fun x ↦ coreInclusion (F.value x)) (fun x y ↦ by
    rw [show (markedCoreDiagram F).action x y = coreMarkedAction F x y from
      diagramOfMarkedActions_action _ _ _ _ x y]
    exact coreMarkedAction_inclusion F x y)

/-- The value is exactly the sharp marking on the original coefficient core. -/
theorem markedCoreDiagram_value (x : B) :
    (markedCoreDiagram F).value x = sharp.obj (markedCore (F.value x) : SSet.{u}) := by
  rfl

/-- The underlying component is the original marked-core inclusion. -/
theorem markedCoreDiagramInclusion_component_hom (x : B) :
    HEq (component (markedCoreDiagramInclusion F) x).hom (markedCore (F.value x)).ι := by
  rw [markedCoreDiagramInclusion, component_ofMarkedComponents]
  exact heq_of_eq (coreInclusion_hom _)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
