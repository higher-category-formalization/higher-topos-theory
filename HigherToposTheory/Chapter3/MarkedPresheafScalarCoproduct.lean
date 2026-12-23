module

public import HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarProduct
import all HigherToposTheory.Chapter3.MarkedPresheafScalarDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafPointwiseLimits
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

variable {B : SmallSimplicialCategory.{u}} (A : MarkedSSet.{u})

local notation "D" => MarkedSimplicialPresheafDiagram B

private def markedScalarMap {F G : D} (f : F ⟶ G) :
    markedScalarDiagram A F ⟶ markedScalarDiagram A G :=
  ofMarkedComponents (fun x ↦ A ◁ component f x) (fun x y ↦ by
    rw [markedScalarAction, markedScalarAction]
    have h := marked_component_action f x y
    apply MarkedSSet.hom_ext
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨g, a, w⟩
    change (a, (F.action x y ≫ component f x).hom.app d (g,w)) =
      (a, (sharpHom x y ◁ component f y ≫ G.action x y).hom.app d (g,w))
    exact congrArg (fun m ↦ (a, m.hom.app d (g,w))) h)

private theorem markedScalarMap_component {F G : D} (f : F ⟶ G) (x : B) :
    component (markedScalarMap A f) x = A ◁ component f x :=
  component_ofMarkedComponents _ _ x

private theorem markedScalarMap_comm {A' : MarkedSSet.{u}} (i : A ⟶ A')
    {F G : D} (f : F ⟶ G) :
    markedScalarMap A f ≫ markedScalarDiagramMapParameter G i =
      markedScalarDiagramMapParameter F i ≫ markedScalarMap A' f := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map (_ ≫ _)
  rw [E.map_comp, E.map_comp]
  change component (markedScalarMap A f) x ≫ component (markedScalarDiagramMapParameter G i) x =
    component (markedScalarDiagramMapParameter F i) x ≫ component (markedScalarMap A' f) x
  rw [markedScalarMap_component, markedScalarMap_component,
    markedScalarDiagramMapParameter_component, markedScalarDiagramMapParameter_component]
  exact whisker_exchange _ _

variable {J : Type u} (X : J → MarkedSimplicialPresheafDiagram B)

local instance : HasColimitsOfShape (Discrete J) D := hasColimitsOfShape_of_markedValues

private def markedScalarCofan : Cofan (fun j ↦ markedScalarDiagram A (X j)) :=
  Cofan.mk (markedScalarDiagram A (∐ X)) (fun j ↦ markedScalarMap A (Sigma.ι X j))

private def markedScalarValueCofanIsColimit (x : B) :
    IsColimit (Cofan.mk (A ⊗ (∐ X).value x) (fun j ↦ A ◁ component (Sigma.ι X j) x)) := by
  let E := evaluate x
  letI : E.IsLeftAdjoint := (cofreeMarkedEvaluationAdjunction x).isLeftAdjoint
  let L := E ⋙ tensorLeft A
  have h : IsColimit (L.mapCocone (colimit.cocone (Discrete.functor X))) :=
    isColimitOfPreserves L (colimit.isColimit (Discrete.functor X))
  let c := Cofan.mk (A ⊗ (∐ X).value x) (fun j ↦ A ◁ component (Sigma.ι X j) x)
  let α : Discrete.functor X ⋙ L ≅ Discrete.functor (fun j ↦ A ⊗ (X j).value x) :=
    Discrete.natIso (fun ⟨j⟩ ↦ Iso.refl (A ⊗ (X j).value x))
  let e : L.mapCocone (colimit.cocone (Discrete.functor X)) ≅ (Cocone.precompose α.hom).obj c :=
    Cocone.ext (Iso.refl _) (fun ⟨j⟩ ↦
      (Category.id_comp (A ◁ component (Sigma.ι X j) x)).trans (Category.comp_id _).symm)
  exact IsColimit.precomposeHomEquiv α c ((IsColimit.equivIsoColimit e) h)

private def markedScalarCofanDesc {Y : D} (f : ∀ j, markedScalarDiagram A (X j) ⟶ Y) :
    markedScalarDiagram A (∐ X) ⟶ Y :=
  ofMarkedComponents (fun x ↦ (markedScalarValueCofanIsColimit A X x).desc
    (Cofan.mk (Y.value x) (fun j ↦ component (f j) x))) (fun x y ↦ by
    let S := (markedScalarCofan A X).pt
    let H := sharpHom x y
    let c (x : B) : Cofan (fun j ↦ A ⊗ (X j).value x) :=
      Cofan.mk (Y.value x) (fun j ↦ component (f j) x)
    let r (x : B) : A ⊗ (∐ X).value x ⟶ Y.value x :=
      (markedScalarValueCofanIsColimit A X x).desc (c x)
    change S.action x y ≫ r x = H ◁ r y ≫ Y.action x y
    apply (isColimitOfPreserves (tensorLeft H) (markedScalarValueCofanIsColimit A X y)).hom_ext
    rintro ⟨j⟩
    let m := markedScalarMap A (Sigma.ι X j)
    have hn := marked_component_action m x y
    have ht := marked_component_action (f j) x y
    have hx : component m x ≫ r x = component (f j) x :=
      (markedScalarMap_component A (Sigma.ι X j) x).symm ▸
        (markedScalarValueCofanIsColimit A X x).fac (c x) ⟨j⟩
    have hy : component m y ≫ r y = component (f j) y :=
      (markedScalarMap_component A (Sigma.ι X j) y).symm ▸
        (markedScalarValueCofanIsColimit A X y).fac (c y) ⟨j⟩
    change (H ◁ (A ◁ component (Sigma.ι X j) y)) ≫ S.action x y ≫ r x =
      (H ◁ (A ◁ component (Sigma.ι X j) y)) ≫ H ◁ r y ≫ Y.action x y
    rw [← markedScalarMap_component]
    change (H ◁ component m y) ≫ (markedScalarDiagram A (∐ X)).action x y ≫ r x =
      (H ◁ component m y) ≫ H ◁ r y ≫ Y.action x y
    rw [← Category.assoc, ← hn, Category.assoc, hx,
      ← Category.assoc (H ◁ component m y), ← MonoidalCategory.whiskerLeft_comp, hy]
    exact ht)

private theorem markedScalarCofanDesc_fac {Y : D}
    (f : ∀ j, markedScalarDiagram A (X j) ⟶ Y) (j : J) :
    markedScalarMap A (Sigma.ι X j) ≫ markedScalarCofanDesc A X f = f j := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change E.map (_ ≫ _) = E.map _
  rw [E.map_comp]
  change component (markedScalarMap A (Sigma.ι X j)) x ≫
      component (markedScalarCofanDesc A X f) x = component (f j) x
  rw [markedScalarMap_component, markedScalarCofanDesc, component_ofMarkedComponents]
  exact (markedScalarValueCofanIsColimit A X x).fac _ ⟨j⟩

private theorem markedScalarCofan_hom_ext {Y : D}
    {f g : markedScalarDiagram A (∐ X) ⟶ Y}
    (h : ∀ j, markedScalarMap A (Sigma.ι X j) ≫ f = markedScalarMap A (Sigma.ι X j) ≫ g) : f = g := by
  apply marked_component_ext
  intro x
  let E := evaluate x
  change component f x = component g x
  apply (markedScalarValueCofanIsColimit A X x).hom_ext
  rintro ⟨j⟩
  have q := congrArg E.map (h j)
  rw [E.map_comp, E.map_comp] at q
  change component (markedScalarMap A (Sigma.ι X j)) x ≫ component f x =
    component (markedScalarMap A (Sigma.ι X j)) x ≫ component g x at q
  rwa [markedScalarMap_component] at q

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
