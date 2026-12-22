module

public import HigherToposTheory.Chapter2.CoherentDiagramColimits
public import HigherToposTheory.Chapter2.CoherentDiagramMapping

/-!
# Simplicial tensors of enriched diagrams

Tensoring multiplies the original values by the simplicial parameter. The
representing maps use the actual enriched Hom of coherent unstraightening.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : SmallSimplicialCategory.{u}}

/-- The action on a tensor leaves the parameter coordinate unchanged. -/
@[expose] def tensorAction (F : SimplicialPresheafDiagram B) (K : SSet.{u}) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ (F.presheaf.value y ⊗ K) ⟶ F.presheaf.value x ⊗ K :=
  (α_ _ _ _).inv ≫ F.presheaf.action x y ▷ K

private theorem tensorAction_id (F : SimplicialPresheafDiagram B) (K : SSet.{u}) (x : B) :
    (λ_ (F.presheaf.value x ⊗ K)).inv ≫ eId SSet.{u} x ▷ (F.presheaf.value x ⊗ K) ≫
      tensorAction F K x x = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨v, k⟩
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_id x) d) v
  · rfl

private theorem tensorAction_comp (F : SimplicialPresheafDiagram B) (K : SSet.{u}) (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (F.presheaf.value z ⊗ K)).inv ≫
      eComp SSet.{u} x y z ▷ (F.presheaf.value z ⊗ K) ≫ tensorAction F K x z =
      (x ⟶[SSet.{u}] y) ◁ tensorAction F K y z ≫ tensorAction F K x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, v, k⟩
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_comp x y z) d) ⟨f, g, v⟩
  · rfl

/-- Tensoring a coherent diagram with a simplicial set retains its action
on the first coordinate. -/
@[expose] def tensorObject (F : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ F.presheaf.value x ⊗ K) (tensorAction F K)
    (by exact tensorAction_id F K) (by exact tensorAction_comp F K)⟩

theorem tensorObject_action (F : SimplicialPresheafDiagram B) (K : SSet.{u}) (x y : B) :
    (tensorObject F K).presheaf.action x y = tensorAction F K x y :=
  SimplicialPresheaf.ofAction_action (fun x ↦ F.presheaf.value x ⊗ K) (tensorAction F K)
    (tensorAction_id F K) (tensorAction_comp F K) x y

/-- A map of diagrams and a map of parameters induce the pointwise tensor map. -/
@[expose] def tensorMap {F G : SimplicialPresheafDiagram B} {K L : SSet.{u}}
    (f : F ⟶ G) (g : K ⟶ L) : tensorObject F K ⟶ tensorObject G L :=
  SimplicialPresheaf.Transformation.ofAction
    (P := (tensorObject F K).presheaf) (Q := (tensorObject G L).presheaf)
    (fun x ↦ component f x ⊗ₘ g) (fun x y ↦ by
      rw [tensorObject_action, tensorObject_action]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨h, v, k⟩
      apply Prod.ext
      · change (component f x).app d ((F.presheaf.action x y).app d ⟨h, v⟩) =
          (G.presheaf.action x y).app d ⟨h, (component f y).app d v⟩
        exact ConcreteCategory.congr_hom
          (congr_app (SimplicialPresheaf.Transformation.action_naturality f x y) d) ⟨h, v⟩
      · rfl)

theorem tensorMap_component {F G : SimplicialPresheafDiagram B} {K L : SSet.{u}}
    (f : F ⟶ G) (g : K ⟶ L) (x : B) :
    component (tensorMap f g) x = component f x ⊗ₘ g :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

/-- The bifunctor of the actual pointwise tensors. -/
@[expose] def tensorBifunctor (B : SmallSimplicialCategory.{u}) :
    SimplicialPresheafDiagram B × SSet.{u} ⥤ SimplicialPresheafDiagram B where
  obj a := tensorObject a.1 a.2
  map a := tensorMap a.1 a.2
  map_id a := by
    apply hom_ext
    intro x
    change component (tensorMap (𝟙 a.1) (𝟙 a.2)) x = component (𝟙 _) x
    rw [tensorMap_component, component_id, component_id, tensorHom_id]
    rfl
  map_comp f g := by
    apply hom_ext
    intro x
    change component (tensorMap (f.1 ≫ g.1) (f.2 ≫ g.2)) x =
      component (tensorMap f.1 f.2 ≫ tensorMap g.1 g.2) x
    rw [component_comp, tensorMap_component, tensorMap_component, tensorMap_component,
      component_comp, tensorHom_comp_tensorHom]

/-- An ordinary map out of the tensor has exactly the action equation of a
parameterized transformation. -/
def tensorHomParameterizedEquiv (F G : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    (tensorObject F K ⟶ G) ≃ SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K where
  toFun f :=
    { app := component f
      naturality x y := by
        have h := SimplicialPresheaf.Transformation.action_naturality f x y
        rwa [tensorObject_action, tensorAction] at h }
  invFun a := SimplicialPresheaf.Transformation.ofAction a.app (fun x y ↦ by
    rw [tensorObject_action, tensorAction]
    exact a.naturality x y)
  left_inv f := by
    apply hom_ext
    intro x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  right_inv a := by
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    exact SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

/-- The pointwise tensor represents the actual enriched mapping object. -/
def tensorMappingHomEquiv (F G : SimplicialPresheafDiagram B) (K : SSet.{u}) :
    (tensorObject F K ⟶ G) ≃ (K ⟶ SimplicialPresheaf.enrichedMapping F.presheaf G.presheaf) :=
  (tensorHomParameterizedEquiv F G K).trans SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv

end

end HigherToposTheory.SimplicialPresheafDiagram
