module

public import HigherToposTheory.Chapter2.CoherentDiagramKanReplacement
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Pointwise colimits of enriched simplicial diagrams

The action on a colimit is induced from the actions on the original diagrams
using preservation of colimits by product with each enriched Hom.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalClosed MonoidalCategory
open CartesianMonoidalCategory
open scoped Simplicial MonoidalCategory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe v w u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

variable {B : SmallSimplicialCategory.{u}}

/-- Evaluation of the original underlying simplicial presheaf. -/
@[expose] def valueFunctor (x : B) : SimplicialPresheafDiagram B ⥤ SSet.{u} where
  obj F := F.presheaf.value x
  map f := component f x
  map_id F := component_id F x
  map_comp f g := component_comp f g x

section Colimit

variable {J : Type w} [Category.{v} J] [HasColimitsOfShape J (Type u)] (D : J ⥤ SimplicialPresheafDiagram B)
  [∀ x, HasColimit (D ⋙ valueFunctor x)]

private abbrev V (x : B) : SSet.{u} := colimit (D ⋙ valueFunctor x)
private abbrev insert (x : B) (i : J) : (D.obj i).presheaf.value x ⟶ V D x :=
  colimit.ι (D ⋙ valueFunctor x) i

private def actionDiagram (x y : B) : J ⥤ SSet.{u} :=
  (D ⋙ valueFunctor y) ⋙ tensorLeft (x ⟶[SSet.{u}] y)

private def actionCocone (x y : B) : Cocone (actionDiagram D x y) where
  pt := V D x
  ι :=
    { app := fun i ↦ (D.obj i).presheaf.action x y ≫ insert D x i
      naturality := fun i j f ↦ by
        change ((x ⟶[SSet.{u}] y) ◁ component (D.map f) y) ≫
            (D.obj j).presheaf.action x y ≫ insert D x j = _
        rw [← Category.assoc, ← SimplicialPresheaf.Transformation.action_naturality, Category.assoc]
        exact congrArg ((D.obj i).presheaf.action x y ≫ ·)
          ((colimit.w (D ⋙ valueFunctor x) f).trans (Category.comp_id _).symm) }

private def action (x y : B) : (x ⟶[SSet.{u}] y) ⊗ V D y ⟶ V D x := by
  let L := tensorLeft (x ⟶[SSet.{u}] y)
  let : L.IsLeftAdjoint := (ihom.adjunction _).isLeftAdjoint
  exact (isColimitOfPreserves L (colimit.isColimit (D ⋙ valueFunctor y))).desc (actionCocone D x y)

private theorem action_insert {x y : B} {d : SimplexCategoryᵒᵖ}
    (h : (x ⟶[SSet.{u}] y).obj d) (i : J) (a : ((D.obj i).presheaf.value y).obj d) :
    (action D x y).app d ⟨h, (insert D y i).app d a⟩ =
      (insert D x i).app d ((D.obj i).presheaf.action x y |>.app d ⟨h, a⟩) := by
  let L := tensorLeft (x ⟶[SSet.{u}] y)
  let : L.IsLeftAdjoint := (ihom.adjunction _).isLeftAdjoint
  have hh := (isColimitOfPreserves L (colimit.isColimit (D ⋙ valueFunctor y))).fac
    (actionCocone D x y) i
  exact ConcreteCategory.congr_hom (congr_app hh d) ⟨h, a⟩

private theorem represented (x : B) {d : SimplexCategoryᵒᵖ} (a : (V D x).obj d) :
    ∃ (i : J) (z : ((D.obj i).presheaf.value x).obj d), (insert D x i).app d z = a :=
  Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((CategoryTheory.evaluation _ (Type u)).obj d) (colimit.isColimit _)) a

private theorem action_unit (x : B) :
    (λ_ (V D x)).inv ≫ eId SSet.{u} x ▷ V D x ≫ action D x x = 𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  obtain ⟨i, a, rfl⟩ := represented D x a
  change (action D x x).app d ⟨(eId SSet.{u} x).app d PUnit.unit, (insert D x i).app d a⟩ = _
  rw [action_insert]
  exact congrArg ((insert D x i).app d)
    (ConcreteCategory.congr_hom (congr_app ((D.obj i).presheaf.action_id x) d) a)

private theorem action_assoc (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (V D z)).inv ≫ eComp SSet.{u} x y z ▷ V D z ≫
      action D x z = (x ⟶[SSet.{u}] y) ◁ action D y z ≫ action D x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, a⟩
  obtain ⟨i, a, rfl⟩ := represented D z a
  change (action D x z).app d ⟨(eComp SSet.{u} x y z).app d ⟨f, g⟩, (insert D z i).app d a⟩ =
    (action D x y).app d ⟨f, (action D y z).app d ⟨g, (insert D z i).app d a⟩⟩
  rw [action_insert, action_insert, action_insert]
  exact congrArg ((insert D x i).app d)
    (ConcreteCategory.congr_hom (congr_app ((D.obj i).presheaf.action_comp x y z) d) ⟨f, g, a⟩)

private def pointwiseColimit : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (V D) (action D) (action_unit D) (action_assoc D)⟩

private def pointwiseCocone : Cocone D where
  pt := pointwiseColimit D
  ι :=
    { app := fun i ↦ SimplicialPresheaf.Transformation.ofAction (fun x ↦ insert D x i) (fun x y ↦ by
        change (D.obj i).presheaf.action x y ≫ insert D x i =
          (x ⟶[SSet.{u}] y) ◁ insert D y i ≫ (pointwiseColimit D).presheaf.action x y
        rw [show (pointwiseColimit D).presheaf.action x y = action D x y from
          SimplicialPresheaf.ofAction_action (V D) (action D) (action_unit D) (action_assoc D) x y]
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨h, a⟩
        exact (action_insert D h i a).symm)
      naturality := fun i j f ↦ by
        apply hom_ext
        intro x
        simp only [Functor.const_obj_map, component_comp, component_id,
          SimplicialPresheaf.Transformation.mapValue_ofAction]
        exact colimit.w (D ⋙ valueFunctor x) f }

private def pointwiseDesc (c : Cocone D) : pointwiseColimit D ⟶ c.pt :=
  SimplicialPresheaf.Transformation.ofAction (fun x ↦ colimit.desc (D ⋙ valueFunctor x)
    ((valueFunctor x).mapCocone c)) (fun x y ↦ by
    rw [show (pointwiseColimit D).presheaf.action x y = action D x y from
      SimplicialPresheaf.ofAction_action (V D) (action D) (action_unit D) (action_assoc D) x y]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, a⟩
    obtain ⟨i, a, rfl⟩ := represented D y a
    let t (z : B) := colimit.desc (D ⋙ valueFunctor z) ((valueFunctor z).mapCocone c)
    have ht (z : B) (b : ((D.obj i).presheaf.value z).obj d) :
        (t z).app d ((insert D z i).app d b) = (component (c.ι.app i) z).app d b :=
      ConcreteCategory.congr_hom (congr_app (colimit.ι_desc ((valueFunctor z).mapCocone c) i) d) b
    change (t x).app d ((action D x y).app d ⟨h, (insert D y i).app d a⟩) =
      (c.pt.presheaf.action x y).app d ⟨h, (t y).app d ((insert D y i).app d a)⟩
    rw [action_insert, ht, ht]
    exact ConcreteCategory.congr_hom (congr_app
      (SimplicialPresheaf.Transformation.action_naturality (c.ι.app i) x y) d) ⟨h, a⟩)

private def pointwiseCoconeIsColimit : IsColimit (pointwiseCocone D) where
  desc := pointwiseDesc D
  fac c i := by
    apply hom_ext
    intro x
    simp only [pointwiseCocone, pointwiseDesc, component_comp,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact colimit.ι_desc ((valueFunctor x).mapCocone c) i
  uniq c m h := by
    apply hom_ext
    intro x
    simp only [pointwiseDesc, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
    apply colimit.hom_ext
    intro i
    rw [colimit.ι_desc]
    change insert D x i ≫ component m x = component (c.ι.app i) x
    simpa only [pointwiseCocone, component_comp, SimplicialPresheaf.Transformation.mapValue_ofAction]
      using congrArg (fun f ↦ component f x) (h i)

/-- Small colimits of enriched presheaves are computed on their simplicial-set values. -/
instance {J : Type w} [Category.{v} J] [HasColimitsOfShape J (Type u)]
    [HasColimitsOfShape J SSet.{u}] :
    HasColimitsOfShape J (SimplicialPresheafDiagram B) where
  has_colimit D := ⟨⟨pointwiseCocone D, pointwiseCoconeIsColimit D⟩⟩

/-- Evaluation preserves colimits of enriched presheaves. -/
theorem preservesColimitsOfShape_valueFunctor (x : B) [HasColimitsOfShape J SSet.{u}] :
    PreservesColimitsOfShape J (valueFunctor x) := by
  refine ⟨fun {D} ↦ ⟨fun {c} h ↦ ?_⟩⟩
  have hx : IsColimit ((valueFunctor x).mapCocone (pointwiseCocone D)) := by
    apply IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ valueFunctor x))
    refine Cocone.ext (show colimit (D ⋙ valueFunctor x) ≅
        ((valueFunctor x).mapCocone (pointwiseCocone D)).pt from Iso.refl _) ?_
    intro i
    change insert D x i ≫ 𝟙 _ = component ((pointwiseCocone D).ι.app i) x
    rw [Category.comp_id]
    simp only [pointwiseCocone, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact ⟨IsColimit.ofIsoColimit hx ((Cocone.functoriality _ (valueFunctor x)).mapIso
    ((pointwiseCoconeIsColimit D).uniqueUpToIso h))⟩

end Colimit

instance : HasColimitsOfSize.{u, u} (SimplicialPresheafDiagram B) :=
  ⟨fun _ _ ↦ inferInstance⟩

instance (x : B) : PreservesColimitsOfSize.{u, u} (valueFunctor x) :=
  ⟨fun {_} [_] ↦ preservesColimitsOfShape_valueFunctor x⟩

section Limit

variable {J : Type w} [Category.{v} J] (D : J ⥤ SimplicialPresheafDiagram B)
  [∀ x, HasLimit (D ⋙ valueFunctor x)]

private abbrev L (x : B) : SSet.{u} := limit (D ⋙ valueFunctor x)

private def limitAction (x y : B) : (x ⟶[SSet.{u}] y) ⊗ L D y ⟶ L D x :=
  limit.lift (D ⋙ valueFunctor x) (Cone.mk ((x ⟶[SSet.{u}] y) ⊗ L D y) {
    app := fun j ↦ (x ⟶[SSet.{u}] y) ◁ limit.π (D ⋙ valueFunctor y) j ≫
      (D.obj j).presheaf.action x y
    naturality := fun i j f ↦ by
      change 𝟙 _ ≫ _ = _ ≫ component (D.map f) x
      rw [Category.id_comp, Category.assoc, SimplicialPresheaf.Transformation.action_naturality,
        ← Category.assoc, ← whiskerLeft_comp]
      exact congrArg (fun g ↦ (x ⟶[SSet.{u}] y) ◁ g ≫ (D.obj j).presheaf.action x y)
        (limit.w (D ⋙ valueFunctor y) f).symm })

@[reassoc]
private theorem limitAction_π (x y : B) (j : J) :
    limitAction D x y ≫ limit.π (D ⋙ valueFunctor x) j =
      (x ⟶[SSet.{u}] y) ◁ limit.π (D ⋙ valueFunctor y) j ≫ (D.obj j).presheaf.action x y :=
  limit.lift_π _ _

private theorem limitAction_id (x : B) :
    (λ_ (L D x)).inv ≫ eId SSet.{u} x ▷ L D x ≫ limitAction D x x = 𝟙 _ := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, Category.assoc, limitAction_π, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  exact ConcreteCategory.congr_hom (congr_app ((D.obj j).presheaf.action_id x) d)
    ((limit.π (D ⋙ valueFunctor x) j).app d a)

private theorem limitAction_comp (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) (L D z)).inv ≫
      eComp SSet.{u} x y z ▷ L D z ≫ limitAction D x z =
      (x ⟶[SSet.{u}] y) ◁ limitAction D y z ≫ limitAction D x y := by
  apply limit.hom_ext
  intro j
  simp only [Category.assoc, limitAction_π, ← whiskerLeft_comp_assoc]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g, a⟩
  exact ConcreteCategory.congr_hom (congr_app ((D.obj j).presheaf.action_comp x y z) d)
    ⟨f, g, (limit.π (D ⋙ valueFunctor z) j).app d a⟩

private def pointwiseLimit : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (L D) (limitAction D) (limitAction_id D) (limitAction_comp D)⟩

private theorem pointwiseLimit_action (x y : B) :
    (pointwiseLimit D).presheaf.action x y = limitAction D x y :=
  SimplicialPresheaf.ofAction_action (L D) (limitAction D) (limitAction_id D) (limitAction_comp D) x y

private def pointwiseCone : Cone D where
  pt := pointwiseLimit D
  π.app j := SimplicialPresheaf.Transformation.ofAction (fun x ↦ limit.π (D ⋙ valueFunctor x) j)
    (fun x y ↦ by
      change (pointwiseLimit D).presheaf.action x y ≫ _ = _
      rw [pointwiseLimit_action, limitAction_π])
  π.naturality i j f := by
    apply hom_ext
    intro x
    simp only [Functor.const_obj_map, component_comp, component_id,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    change limit.π (D ⋙ valueFunctor x) j =
      limit.π (D ⋙ valueFunctor x) i ≫ (D ⋙ valueFunctor x).map f
    exact (limit.w (D ⋙ valueFunctor x) f).symm

private def pointwiseLift (c : Cone D) : c.pt ⟶ pointwiseLimit D :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ limit.lift (D ⋙ valueFunctor x) ((valueFunctor x).mapCone c)) (fun x y ↦ by
      rw [pointwiseLimit_action]
      apply limit.hom_ext
      intro j
      simp only [Category.assoc, limit.lift_π, limitAction_π, ← whiskerLeft_comp_assoc,
        Functor.mapCone_π_app]
      exact SimplicialPresheaf.Transformation.action_naturality (c.π.app j) x y)

private def pointwiseConeIsLimit : IsLimit (pointwiseCone D) where
  lift := pointwiseLift D
  fac c j := by
    apply hom_ext
    intro x
    simp only [pointwiseCone, pointwiseLift, component_comp,
      SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact limit.lift_π ((valueFunctor x).mapCone c) j
  uniq c m hm := by
    apply hom_ext
    intro x
    change component m x = component (pointwiseLift D c) x
    simp only [pointwiseLift, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
    apply limit.hom_ext
    intro j
    rw [limit.lift_π]
    change component m x ≫ limit.π (D ⋙ valueFunctor x) j = component (c.π.app j) x
    simpa only [pointwiseCone, component_comp, SimplicialPresheaf.Transformation.mapValue_ofAction]
      using congrArg (fun f ↦ component f x) (hm j)

instance {J : Type w} [Category.{v} J] [HasLimitsOfShape J SSet.{u}] :
    HasLimitsOfShape J (SimplicialPresheafDiagram B) where
  has_limit D := ⟨⟨pointwiseCone D, pointwiseConeIsLimit D⟩⟩

/-- Evaluation preserves limits of enriched presheaves. -/
theorem preservesLimitsOfShape_valueFunctor (x : B) [HasLimitsOfShape J SSet.{u}] :
    PreservesLimitsOfShape J (valueFunctor x) := by
  refine ⟨fun {D} ↦ ⟨fun {c} h ↦ ?_⟩⟩
  have hx : IsLimit ((valueFunctor x).mapCone (pointwiseCone D)) := by
    apply IsLimit.ofIsoLimit (limit.isLimit (D ⋙ valueFunctor x))
    refine Cone.ext (show limit (D ⋙ valueFunctor x) ≅
        ((valueFunctor x).mapCone (pointwiseCone D)).pt from Iso.refl _) ?_
    intro i
    change limit.π (D ⋙ valueFunctor x) i = 𝟙 _ ≫ component ((pointwiseCone D).π.app i) x
    rw [Category.id_comp]
    simp only [pointwiseCone, component, SimplicialPresheaf.Transformation.mapValue_ofAction]
  exact ⟨IsLimit.ofIsoLimit hx ((Cone.functoriality _ (valueFunctor x)).mapIso
    ((pointwiseConeIsLimit D).uniqueUpToIso h))⟩

end Limit
end
end HigherToposTheory.SimplicialPresheafDiagram
