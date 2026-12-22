module

public import HigherToposTheory.Chapter2.CoherentDiagramTensor
public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import HigherToposTheory.Chapter2.CovariantSimplicialModel
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Pointwise powers of the original simplicial diagrams

The product tensor and the pointwise internal hom form a parametrized
adjunction on the original enriched diagrams.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : SmallSimplicialCategory.{u}}

/-- The action transposed across evaluation of the parameter. -/
def powerActionTranspose (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x y : B) :
    K ⊗ ((x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (F.presheaf.value y)) ⟶ F.presheaf.value x :=
  let H := x ⟶[SSet.{u}] y
  let E := (ihom K).obj (F.presheaf.value y)
  let xy : K ⊗ (H ⊗ E) ⟶ H := snd K (H ⊗ E) ≫ fst H E
  let kv : K ⊗ (H ⊗ E) ⟶ K ⊗ E :=
    lift (fst K (H ⊗ E)) (snd K (H ⊗ E) ≫ snd H E)
  lift xy (kv ≫ (ihom.ev K).app (F.presheaf.value y)) ≫ F.presheaf.action x y

/-- The action on a pointwise power uses the original action at each parameter. -/
def powerAction (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (F.presheaf.value y) ⟶
      (ihom K).obj (F.presheaf.value x) :=
  curry (powerActionTranspose K F x y)

private theorem powerAction_eval (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x y : B)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) (h : (x ⟶[SSet.{u}] y).obj d)
    (v : ((ihom K).obj (F.presheaf.value y)).obj d) :
    ((ihom.ev K).app (F.presheaf.value x)).app d ⟨k, (powerAction K F x y).app d ⟨h, v⟩⟩ =
      (F.presheaf.action x y).app d ⟨h, ((ihom.ev K).app (F.presheaf.value y)).app d ⟨k, v⟩⟩ := by
  let a := powerActionTranspose K F x y
  change ((K ◁ curry a ≫ (ihom.ev K).app (F.presheaf.value x)).app d) ⟨k, h, v⟩ =
    (a.app d) ⟨k, h, v⟩
  exact congrArg (fun f : K ⊗ ((x ⟶[SSet.{u}] y) ⊗ (ihom K).obj (F.presheaf.value y)) ⟶
      F.presheaf.value x ↦ f.app d ⟨k, h, v⟩)
    (whiskerLeft_curry_ihom_ev_app K (F.presheaf.value x) a)

/-- The pointwise power action respects the enriched identity. -/
theorem powerAction_id (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x : B) :
    (λ_ ((ihom K).obj (F.presheaf.value x))).inv ≫
      eId SSet.{u} x ▷ ((ihom K).obj (F.presheaf.value x)) ≫ powerAction K F x x = 𝟙 _ := by
  apply uncurry_injective
  simp only [uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, v⟩
  change ((ihom.ev K).app (F.presheaf.value x)).app d
    ⟨k, (powerAction K F x x).app d ⟨(eId SSet.{u} x).app d PUnit.unit, v⟩⟩ = _
  rw [powerAction_eval]
  exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_id x) d)
    (((ihom.ev K).app (F.presheaf.value x)).app d ⟨k, v⟩)

/-- The pointwise power action respects enriched composition. -/
theorem powerAction_comp (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x y z : B) :
    (α_ (x ⟶[SSet.{u}] y) (y ⟶[SSet.{u}] z) ((ihom K).obj (F.presheaf.value z))).inv ≫
      eComp SSet.{u} x y z ▷ ((ihom K).obj (F.presheaf.value z)) ≫ powerAction K F x z =
      (x ⟶[SSet.{u}] y) ◁ powerAction K F y z ≫ powerAction K F x y := by
  apply uncurry_injective
  simp only [uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨k, h, g, v⟩
  change ((ihom.ev K).app (F.presheaf.value x)).app d
      ⟨k, (powerAction K F x z).app d ⟨(eComp SSet.{u} x y z).app d ⟨h, g⟩, v⟩⟩ =
    ((ihom.ev K).app (F.presheaf.value x)).app d
      ⟨k, (powerAction K F x y).app d ⟨h, (powerAction K F y z).app d ⟨g, v⟩⟩⟩
  rw [powerAction_eval, powerAction_eval, powerAction_eval]
  exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_comp x y z) d)
    ⟨h, g, ((ihom.ev K).app (F.presheaf.value z)).app d ⟨k, v⟩⟩

/-- The cotensor with pointwise internal hom values. -/
@[expose] def cotensorObject (K : SSet.{u}) (F : SimplicialPresheafDiagram B) :
    SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ (ihom K).obj (F.presheaf.value x))
    (powerAction K F) (powerAction_id K F) (powerAction_comp K F)⟩

private theorem cotensorObject_action (K : SSet.{u}) (F : SimplicialPresheafDiagram B) (x y : B) :
    (cotensorObject K F).presheaf.action x y = powerAction K F x y :=
  SimplicialPresheaf.ofAction_action (fun x ↦ (ihom K).obj (F.presheaf.value x))
    (powerAction K F) (powerAction_id K F) (powerAction_comp K F) x y

private abbrev powerEquiv (K X Y : SSet.{u}) :
    (X ⊗ K ⟶ Y) ≃ (X ⟶ (ihom K).obj Y) :=
  (sliceSimplicialProductAdjunction K).homEquiv X Y

private theorem powerEquiv_eval (K : SSet.{u}) {X Y : SSet.{u}} (f : X ⊗ K ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (x : X.obj d) (k : K.obj d) :
    ((ihom.ev K).app Y).app d ⟨k, (powerEquiv K X Y f).app d x⟩ = f.app d ⟨x, k⟩ := by
  exact ConcreteCategory.congr_hom
    (congr_app (whiskerLeft_curry_ihom_ev_app K Y ((β_ K X).hom ≫ f)) d) ⟨k, x⟩

private theorem powerEquiv_natural (K : SSet.{u}) {F G : SimplicialPresheafDiagram B}
    (f : ∀ x, (F.presheaf.value x ⊗ K) ⟶ G.presheaf.value x) :
    (∀ x y : B, (x ⟶[SSet.{u}] y) ◁ f y ≫ G.presheaf.action x y =
      (tensorObject F K).presheaf.action x y ≫ f x) ↔
    (∀ x y : B, (x ⟶[SSet.{u}] y) ◁ powerEquiv K _ _ (f y) ≫
        (cotensorObject K G).presheaf.action x y =
      F.presheaf.action x y ≫ powerEquiv K _ _ (f x)) := by
  have eval_eq (x y : B) : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d)
      (h : (x ⟶[SSet.{u}] y).obj d) (v : (F.presheaf.value y).obj d),
      ((ihom.ev K).app (G.presheaf.value x)).app d
        ⟨k, (powerAction K G x y).app d ⟨h, (powerEquiv K _ _ (f y)).app d v⟩⟩ =
        (G.presheaf.action x y).app d ⟨h, (f y).app d ⟨v, k⟩⟩ := by
    intros
    rw [powerAction_eval, powerEquiv_eval]
  constructor
  · intro hf x y
    rw [cotensorObject_action]
    apply uncurry_injective
    simp only [uncurry_eq]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨k, h, v⟩
    change _ = ((ihom.ev K).app (G.presheaf.value x)).app d
      ⟨k, (powerEquiv K _ _ (f x)).app d ((F.presheaf.action x y).app d ⟨h, v⟩)⟩
    rw [powerEquiv_eval]
    refine (eval_eq x y d k h v).trans ?_
    have he := hf x y
    rw [tensorObject_action] at he
    exact ConcreteCategory.congr_hom (congr_app he d) ⟨h, v, k⟩
  · intro hf x y
    rw [tensorObject_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, v, k⟩
    have he := hf x y
    rw [cotensorObject_action] at he
    have hw := ConcreteCategory.congr_hom (congr_app he d) ⟨h, v⟩
    change (G.presheaf.action x y).app d ⟨h, (f y).app d ⟨v, k⟩⟩ =
      (f x).app d ⟨(F.presheaf.action x y).app d ⟨h, v⟩, k⟩
    rw [← powerEquiv_eval K (f x) d ((F.presheaf.action x y).app d ⟨h, v⟩) k,
      ← eval_eq x y d k h v]
    exact congrArg (fun w ↦ ((ihom.ev K).app (G.presheaf.value x)).app d ⟨k, w⟩) hw

/-- Transposing an actual map of diagrams is computed by each value adjunction. -/
def tensorCotensorHomEquiv (K : SSet.{u}) (F G : SimplicialPresheafDiagram B) :
    (tensorObject F K ⟶ G) ≃ (F ⟶ cotensorObject K G) where
  toFun f := SimplicialPresheaf.Transformation.ofAction
    (P := F.presheaf) (Q := (cotensorObject K G).presheaf)
    (fun x ↦ powerEquiv K _ _ (component f x))
    (fun x y ↦ ((powerEquiv_natural K _).1 (fun x y ↦
      (SimplicialPresheaf.Transformation.action_naturality f x y).symm) x y).symm)
  invFun f := SimplicialPresheaf.Transformation.ofAction
    (P := (tensorObject F K).presheaf) (Q := G.presheaf)
    (fun x ↦ (powerEquiv K _ _).symm (component f x))
    (fun x y ↦ ((powerEquiv_natural (F := F) (G := G) K
      (fun x ↦ (powerEquiv K _ _).symm (component f x))).2 (fun x y ↦ by
      simp only [Equiv.apply_symm_apply]
      exact (SimplicialPresheaf.Transformation.action_naturality f x y).symm) x y).symm)
  left_inv f := by
    apply hom_ext
    intro x
    simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction, Equiv.symm_apply_apply]
  right_inv f := by
    apply hom_ext
    intro x
    simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction, Equiv.apply_symm_apply]

theorem tensorCotensorHomEquiv_component (K : SSet.{u}) {F G : SimplicialPresheafDiagram B}
    (f : tensorObject F K ⟶ G) (x : B) :
    component (tensorCotensorHomEquiv K F G f) x = (sliceSimplicialProductAdjunction K).homEquiv _ _ (component f x) :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private theorem powerEquiv_parameter {K L X Y : SSet.{u}} (k : K ⟶ L) (f : X ⊗ L ⟶ Y) :
    powerEquiv K X Y (X ◁ k ≫ f) =
      powerEquiv L X Y f ≫ (internalHom.map k.op).app Y := by
  change curry ((β_ K X).hom ≫ X ◁ k ≫ f) =
    curry ((β_ L X).hom ≫ f) ≫ (MonoidalClosed.pre k).app Y
  rw [← BraidedCategory.braiding_naturality_left_assoc k X f]
  exact (curry_pre_app k _).symm

/-- A change of parameter and a map of diagrams induce a map of pointwise powers. -/
def cotensorMap {K L : SSet.{u}} (k : K ⟶ L)
    {F G : SimplicialPresheafDiagram B} (f : F ⟶ G) :
    cotensorObject L F ⟶ cotensorObject K G :=
  tensorCotensorHomEquiv K _ _
    (tensorMap (𝟙 (cotensorObject L F)) k ≫ (tensorCotensorHomEquiv L _ F).symm (𝟙 _) ≫ f)

theorem cotensorMap_component {K L : SSet.{u}} (k : K ⟶ L)
    {F G : SimplicialPresheafDiagram B} (f : F ⟶ G) (x : B) :
    component (cotensorMap k f) x =
      (internalHom.map k.op).app (F.presheaf.value x) ≫ (ihom K).map (component f x) := by
  let g := (tensorCotensorHomEquiv L (cotensorObject L F) F).symm (𝟙 _)
  rw [cotensorMap, tensorCotensorHomEquiv_component, component_comp, tensorMap_component,
    component_id, id_tensorHom]
  change powerEquiv K _ _ (_ ◁ k ≫ component (g ≫ f) x) = _
  rw [powerEquiv_parameter]
  have h := tensorCotensorHomEquiv_component L g x
  change component (tensorCotensorHomEquiv L (cotensorObject L F) F g) x =
    (sliceSimplicialProductAdjunction L).homEquiv _ _ (component g x) at h
  rw [show tensorCotensorHomEquiv L (cotensorObject L F) F g = 𝟙 _ from
    Equiv.apply_symm_apply _ _, component_id] at h
  rw [component_comp]
  change ((sliceSimplicialProductAdjunction L).homEquiv _ _
    (component g x ≫ component f x)) ≫ _ = _
  rw [(sliceSimplicialProductAdjunction L).homEquiv_naturality_right (component g x) (component f x),
    ← h, Category.id_comp]
  exact ((internalHom.map k.op).naturality (component f x)).symm

/-- Evaluation of a fixed-parameter cotensor map is the internal hom functor. -/
theorem cotensorMap_id_parameter (K : SSet.{u}) {F G : SimplicialPresheafDiagram B}
    (f : F ⟶ G) (x : B) :
    component (cotensorMap (𝟙 K) f) x = (ihom K).map (component f x) := by
  rw [cotensorMap_component, op_id, internalHom.map_id, NatTrans.id_app, Category.id_comp]

/-- Evaluation of a parameter change is internal hom precomposition. -/
theorem cotensorMap_id_diagram {K L : SSet.{u}} (k : K ⟶ L)
    (F : SimplicialPresheafDiagram B) (x : B) :
    component (cotensorMap k (𝟙 F)) x = (internalHom.map k.op).app (F.presheaf.value x) := by
  rw [cotensorMap_component, component_id, (ihom K).map_id]
  exact Category.comp_id _

/-- The cotensor is contravariant in the simplicial parameter. -/
@[expose] def cotensorBifunctor (B : SmallSimplicialCategory.{u}) :
    SSet.{u}ᵒᵖ ⥤ SimplicialPresheafDiagram B ⥤ SimplicialPresheafDiagram B where
  obj K :=
    { obj := cotensorObject K.unop
      map := fun f ↦ cotensorMap (𝟙 K.unop) f
      map_id := fun F ↦ by
        apply hom_ext
        intro x
        rw [cotensorMap_id_parameter, component_id, (ihom K.unop).map_id, component_id]
        rfl
      map_comp := fun f g ↦ by
        apply hom_ext
        intro x
        rw [component_comp, cotensorMap_id_parameter, cotensorMap_id_parameter,
          cotensorMap_id_parameter, component_comp, (ihom K.unop).map_comp] }
  map k :=
    { app := fun F ↦ cotensorMap k.unop (𝟙 F)
      naturality := fun F G f ↦ by
        apply hom_ext
        intro x
        change component (cotensorMap (𝟙 _) f ≫ cotensorMap k.unop (𝟙 G)) x =
          component (cotensorMap k.unop (𝟙 F) ≫ cotensorMap (𝟙 _) f) x
        rw [component_comp, component_comp, cotensorMap_id_parameter, cotensorMap_id_diagram,
          cotensorMap_id_diagram, cotensorMap_id_parameter, Quiver.Hom.op_unop]
        exact (internalHom.map k).naturality (component f x) }
  map_id K := by
    refine NatTrans.ext (funext fun F ↦ ?_)
    apply hom_ext
    intro x
    change component (cotensorMap (𝟙 K).unop (𝟙 F)) x = component (𝟙 (cotensorObject K.unop F)) x
    rw [cotensorMap_id_diagram, Quiver.Hom.op_unop, internalHom.map_id, NatTrans.id_app, component_id]
    rfl
  map_comp k l := by
    refine NatTrans.ext (funext fun F ↦ ?_)
    apply hom_ext
    intro x
    change component (cotensorMap (k ≫ l).unop (𝟙 F)) x =
      component (cotensorMap k.unop (𝟙 F) ≫ cotensorMap l.unop (𝟙 F)) x
    rw [component_comp, cotensorMap_id_diagram, cotensorMap_id_diagram, cotensorMap_id_diagram,
      Quiver.Hom.op_unop, Quiver.Hom.op_unop, Quiver.Hom.op_unop, internalHom.map_comp, NatTrans.comp_app]

/-- Tensor and cotensor are adjoint in the diagram variable. -/
def tensorCotensorAdjunction (B : SmallSimplicialCategory.{u}) :
    (Functor.curry.obj (tensorBifunctor B)).flip ⊣₂ cotensorBifunctor B :=
  ParametrizedAdjunction.mk'
    (fun K ↦ Adjunction.mkOfHomEquiv
      { homEquiv := tensorCotensorHomEquiv K
        homEquiv_naturality_left_symm := by
          intro F G H f g
          change (tensorCotensorHomEquiv K F H).symm (f ≫ g) =
            tensorMap f (𝟙 K) ≫ (tensorCotensorHomEquiv K G H).symm g
          apply (tensorCotensorHomEquiv K F H).injective
          rw [Equiv.apply_symm_apply]
          apply hom_ext
          intro x
          simp only [tensorCotensorHomEquiv_component, component_comp, tensorMap_component, tensorHom_id]
          let z := (tensorCotensorHomEquiv K G H).symm g
          have h := tensorCotensorHomEquiv_component K z x
          change component (tensorCotensorHomEquiv K G H z) x = _ at h
          rw [show tensorCotensorHomEquiv K G H z = g from Equiv.apply_symm_apply _ _] at h
          exact (congrArg (component f x ≫ ·) h).trans
            ((sliceSimplicialProductAdjunction K).homEquiv_naturality_left
              (component f x) (component z x)).symm
        homEquiv_naturality_right := by
          intro F G H f g
          change tensorCotensorHomEquiv K F H (f ≫ g) =
            tensorCotensorHomEquiv K F G f ≫ cotensorMap (𝟙 K) g
          apply hom_ext
          intro x
          rw [tensorCotensorHomEquiv_component, component_comp, component_comp,
            tensorCotensorHomEquiv_component, cotensorMap_id_parameter]
          exact (sliceSimplicialProductAdjunction K).homEquiv_naturality_right _ _ })
    (by
      intro K L k F G f
      simp only [Adjunction.mkOfHomEquiv_homEquiv]
      change tensorCotensorHomEquiv K F G (tensorMap (𝟙 F) k ≫ f) =
        tensorCotensorHomEquiv L F G f ≫ cotensorMap k (𝟙 G)
      apply hom_ext
      intro x
      rw [tensorCotensorHomEquiv_component, component_comp, component_comp,
        tensorMap_component, component_id, id_tensorHom, tensorCotensorHomEquiv_component,
        cotensorMap_id_diagram]
      exact powerEquiv_parameter k (component f x))

end

end HigherToposTheory.SimplicialPresheafDiagram
