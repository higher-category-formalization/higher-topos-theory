module

public import HigherToposTheory.Chapter3.MarkedLabelCategory
import HigherToposTheory.Chapter3.FullyFaithfulNerve
import all HigherToposTheory.Chapter3.MarkedLabelCategory
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-!
# Diagrams with values in a family of marked simplicial sets

A marked simplicial presheaf diagram on `B` is the same as a simplicial functor from `B` to the
category of its values. This file uses this to compare diagrams with functors to the category of
small quasicategories.

* `labelEvaluation val` is the tautological diagram on `labelCategory val`.
* `diagramLabel val R` is the functor given by the diagram `R`, with target enlarged by the family
  `val`; the restriction of the tautological diagram along it is `R` (`restrictDiagramLabelIso`).
* `ambientInclusion val` is the fully faithful inclusion of the category of small quasicategories
  into its enlargement by the family `val`.
* `areHomotopic_nerve_of_common_diagram`: two functors to the category of small quasicategories
  induce homotopic maps on coherent nerves if one diagram maps to both of their diagrams by
  pointwise categorical equivalences.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

namespace MarkedSimplicialPresheafDiagram

variable {B D : SmallSimplicialCategory.{u}}

/-- Maps of marked values that commute with the actions are a map of marked diagrams. -/
def homOfValues (F G : MarkedSimplicialPresheafDiagram B) (m : ∀ b, F.value b ⟶ G.value b)
    (h : ∀ x y, F.diagram.presheaf.action x y ≫ (m x).hom =
      (x ⟶[SSet.{u}] y) ◁ (m y).hom ≫ G.diagram.presheaf.action x y) : F ⟶ G where
  hom := SimplicialPresheaf.Transformation.ofAction (fun b ↦ (m b).hom) h
  map_mem x a ha := by
    rw [show SimplicialPresheafDiagram.component _ x = (m x).hom from
      SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _]
    exact (m x).map_mem ha

private theorem homOfValues_component (F G : MarkedSimplicialPresheafDiagram B)
    (m : ∀ b, F.value b ⟶ G.value b)
    (h : ∀ x y, F.diagram.presheaf.action x y ≫ (m x).hom =
      (x ⟶[SSet.{u}] y) ◁ (m y).hom ≫ G.diagram.presheaf.action x y) (b : B) :
    SimplicialPresheafDiagram.component (homOfValues F G m h).hom b = (m b).hom :=
  SimplicialPresheaf.Transformation.mapValue_ofAction (fun b ↦ (m b).hom) h b

private theorem inverse_action (F G : MarkedSimplicialPresheafDiagram B)
    (e : ∀ b, F.value b ≅ G.value b)
    (h : ∀ x y, F.diagram.presheaf.action x y ≫ (e x).hom.hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).hom.hom ≫ G.diagram.presheaf.action x y) (x y : B) :
    G.diagram.presheaf.action x y ≫ (e x).inv.hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).inv.hom ≫ F.diagram.presheaf.action x y := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, v⟩
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (h x y) d) ⟨f, (e y).inv.hom.app d v⟩
  have h₂ : (e y).hom.hom.app d ((e y).inv.hom.app d v) = v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg MarkedSSet.Hom.hom (e y).inv_hom_id) d) v
  have h₃ (w : (F.value x).obj.obj d) : (e x).inv.hom.app d ((e x).hom.hom.app d w) = w :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg MarkedSSet.Hom.hom (e x).hom_inv_id) d) w
  exact (congrArg ((e x).inv.hom.app d) (h₁.trans (congrArg
    (fun w ↦ (G.diagram.presheaf.action x y).app d ⟨f, w⟩) h₂)).symm).trans (h₃ _)

/-- Isomorphisms of marked values that commute with the actions are an isomorphism of marked
diagrams. -/
def isoOfValues (F G : MarkedSimplicialPresheafDiagram B) (e : ∀ b, F.value b ≅ G.value b)
    (h : ∀ x y, F.diagram.presheaf.action x y ≫ (e x).hom.hom =
      (x ⟶[SSet.{u}] y) ◁ (e y).hom.hom ≫ G.diagram.presheaf.action x y) : F ≅ G where
  hom := homOfValues F G (fun b ↦ (e b).hom) h
  inv := homOfValues G F (fun b ↦ (e b).inv) (inverse_action F G e h)
  hom_inv_id := Hom.ext (SimplicialPresheafDiagram.hom_ext fun b ↦ by
    refine (SimplicialPresheafDiagram.component_comp _ _ _).trans ?_
    rw [homOfValues_component, homOfValues_component]
    exact (congrArg MarkedSSet.Hom.hom (e b).hom_inv_id).trans
      (SimplicialPresheafDiagram.component_id _ _).symm)
  inv_hom_id := Hom.ext (SimplicialPresheafDiagram.hom_ext fun b ↦ by
    refine (SimplicialPresheafDiagram.component_comp _ _ _).trans ?_
    rw [homOfValues_component, homOfValues_component]
    exact (congrArg MarkedSSet.Hom.hom (e b).inv_hom_id).trans
      (SimplicialPresheafDiagram.component_id _ _).symm)

/-- The action on a restricted diagram. -/
private theorem restrict_obj_action (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x y : B) :
    ((restrict i).obj F).diagram.presheaf.action x y =
      i.map x y ▷ (F.value (i.obj y)).obj ≫ F.diagram.presheaf.action (i.obj x) (i.obj y) := by
  have h := SimplicialPresheafDiagram.restrictValueIso_action i F.diagram x y
  change _ ≫ 𝟙 _ = (i.map x y ⊗ₘ 𝟙 _) ≫ _ at h
  rw [Category.comp_id, tensorHom_id] at h
  exact h

end MarkedSimplicialPresheafDiagram

section Labels

variable {T : Type u} (val : T → MarkedSSet.{u})

set_option backward.isDefEq.respectTransparency false in
/-- The diagram on `labelCategory val` that takes each object to the corresponding member of the
family. -/
def labelEvaluation : MarkedSimplicialPresheafDiagram (labelCategory val) where
  diagram := ⟨SimplicialPresheaf.ofAction (fun x ↦ (labelValue x).obj) labelEval labelEval_id
    labelEval_comp⟩
  marked x := (labelValue x).marked
  const_mem x := (labelValue x).const_mem
  action_mem {x y} g {e} he := by
    rw [SimplicialPresheaf.translateSimplex_eq, SimplicialPresheaf.ofAction_action]
    let a := MarkedSSet.sharpEvaluation (labelValue y) (labelValue x)
    have ha : lift g e ∈ (MarkedSSet.sharp.obj (x ⟶[SSet.{u}] y) ⊗ labelValue y).marked := by
      change (lift g e ≫ fst _ _ ∈ Set.univ) ∧ (lift g e ≫ snd _ _ ∈ (labelValue y).marked)
      exact ⟨trivial, by rwa [lift_snd]⟩
    exact a.map_mem ha

attribute [local irreducible] labelEval labelHom

private theorem labelEvaluation_action (x y : labelCategory val) :
    (labelEvaluation val).diagram.presheaf.action x y = labelEval x y :=
  SimplicialPresheaf.ofAction_action (fun x ↦ (labelValue x).obj) labelEval labelEval_id
    labelEval_comp x y

variable {val} {B : SmallSimplicialCategory.{u}}

variable (val) (R : MarkedSimplicialPresheafDiagram B)

/-- The object given by the value of a diagram. -/
private abbrev valueLabel (b : B) : labelCategory (Sum.elim val R.value) :=
  memberLabel (val := Sum.elim val R.value) (Sum.inr b)

private abbrev valueLabelMap (x y : B) :
    (x ⟶[SSet.{u}] y) ⟶ (valueLabel val R x ⟶[SSet.{u}] valueLabel val R y) :=
  labelHom (val := Sum.elim val R.value) (x := valueLabel val R x) (y := valueLabel val R y)
    (K := x ⟶[SSet.{u}] y) (R.action x y)

private theorem lact_valueLabelMap (x y : B) {d : SimplexCategoryᵒᵖ}
    (f : (x ⟶[SSet.{u}] y).obj d) (v : (R.value y).obj.obj d) :
    lact (x := valueLabel val R x) (y := valueLabel val R y)
      ((valueLabelMap val R x y).app d f) v = (R.diagram.presheaf.action x y).app d ⟨f, v⟩ :=
  lact_labelHom (x := valueLabel val R x) (y := valueLabel val R y)
    (K := x ⟶[SSet.{u}] y) (R.action x y) f v

set_option backward.isDefEq.respectTransparency false in
/-- A marked diagram as a functor to the category of its values, enlarged by a further family. -/
def diagramLabel : B ⟶ labelCategory (Sum.elim val R.value) where
  obj b := memberLabel (val := Sum.elim val R.value) (Sum.inr b)
  map x y := labelHom (val := Sum.elim val R.value) (x := memberLabel (Sum.inr x))
    (y := memberLabel (Sum.inr y)) (K := x ⟶[SSet.{u}] y) (R.action x y)
  map_id x := by
    apply hom_ext_lact
    rintro d ⟨⟩ v
    have h₁ := lact_valueLabelMap val R x x ((eId SSet.{u} x).app d PUnit.unit) v
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.diagram.presheaf.action_id x) d) v
    exact h₁.trans (Eq.trans h₂ (lact_id (valueLabel val R x) v).symm)
  map_comp x y z := by
    apply hom_ext_lact
    rintro d ⟨f, g⟩ v
    have h₁ := lact_valueLabelMap val R x z ((eComp SSet.{u} x y z).app d ⟨f, g⟩) v
    have h₂ := ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.diagram.presheaf.action_comp x y z) d) ⟨f, g, v⟩
    have h₃ := lact_comp (x := valueLabel val R x) (y := valueLabel val R y)
      (z := valueLabel val R z) ((valueLabelMap val R x y).app d f)
      ((valueLabelMap val R y z).app d g) v
    rw [lact_valueLabelMap val R y z, lact_valueLabelMap val R x y] at h₃
    exact h₁.trans (h₂.trans h₃.symm)

/-- The diagram of the functor `diagramLabel val R` is the original diagram. -/
def restrictDiagramLabelIso : (MarkedSimplicialPresheafDiagram.restrict (diagramLabel val R)).obj
    (labelEvaluation (Sum.elim val R.value)) ≅ R :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _ (fun b ↦ Iso.refl (R.value b)) fun x y ↦ by
    have h₁ := MarkedSimplicialPresheafDiagram.restrict_obj_action (diagramLabel val R)
      (labelEvaluation (Sum.elim val R.value)) x y
    rw [labelEvaluation_action] at h₁
    have h₂ := h₁.trans (labelHom_eval (x := valueLabel val R x) (y := valueLabel val R y)
      (K := x ⟶[SSet.{u}] y) (R.action x y))
    exact (Category.comp_id _).trans (h₂.trans ((congrArg (· ≫ R.diagram.presheaf.action x y)
      (MonoidalCategory.whiskerLeft_id (x ⟶[SSet.{u}] y) (R.value y).obj)).trans
        (Category.id_comp _)).symm)

end Labels

/-! ### The ambient category of small quasicategories -/

section Ambient

variable {T : Type (u + 1)} (val : T → MarkedSSet.{u + 1})

/-- The family of all small quasicategories, enlarged by a further family. -/
abbrev ambientSum : SmallQuasicategory.{u} ⊕ T → MarkedSSet.{u + 1} :=
  Sum.elim smallQuasicategoryMarkedValue.{u} val

set_option backward.isDefEq.respectTransparency false in
/-- The fully faithful inclusion of the opposite of the simplicial category of small
quasicategories into its enlargement by a further family of marked simplicial sets. -/
def ambientInclusion : ambientOppositeQuasicategories.{u} ⟶ labelCategory (ambientSum.{u} val) where
  obj x := memberLabel (val := ambientSum.{u} val)
    (Sum.inl (show SmallQuasicategory.{u}ᵒᵖ from x).unop)
  map x y := 𝟙 (x ⟶[SSet.{u + 1}] y)
  map_id x := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u + 1} x y z ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u + 1} x y z
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

/-- The inclusion is an isomorphism on simplicial Homs. -/
theorem isIso_ambientInclusion_map (x y : ambientOppositeQuasicategories.{u}) :
    IsIso ((ambientInclusion.{u} val).map x y) :=
  inferInstanceAs (IsIso (𝟙 (x ⟶[SSet.{u + 1}] y)))

/-- The inclusion is injective on objects. -/
theorem ambientInclusion_obj_injective : Function.Injective (ambientInclusion.{u} val).obj := by
  intro x y h
  exact Opposite.unop_injective (Sum.inl_injective (Opposite.op_injective h))

private theorem ambientMarkedEvaluation_action (x y : ambientOppositeQuasicategories.{u}) :
    ambientMarkedEvaluation.{u}.diagram.presheaf.action x y = eval x y :=
  SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj) eval eval_id eval_comp x y

variable {B : SmallSimplicialCategory.{u + 1}}

private theorem ambientInclusion_eval (x y : ambientOppositeQuasicategories.{u}) :
    labelEval (val := ambientSum.{u} val) ((ambientInclusion.{u} val).obj x)
      ((ambientInclusion.{u} val).obj y) =
        ambientMarkedEvaluation.{u}.diagram.presheaf.action x y := by
  rw [ambientMarkedEvaluation_action]
  rfl

/-- The diagram of the composite of a functor to the ambient category with the inclusion is the
diagram of small quasicategories given by the functor. -/
def restrictAmbientInclusionIso (Φ : B ⟶ ambientOppositeQuasicategories.{u}) :
    (MarkedSimplicialPresheafDiagram.restrict (Φ ≫ ambientInclusion.{u} val)).obj
      (labelEvaluation (ambientSum.{u} val)) ≅
    (MarkedSimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{u} :=
  MarkedSimplicialPresheafDiagram.isoOfValues _ _
    (fun b ↦ Iso.refl (ambientMarkedValue (Φ.obj b))) fun x y ↦ by
    have h₁ := MarkedSimplicialPresheafDiagram.restrict_obj_action
      (Φ ≫ ambientInclusion.{u} val) (labelEvaluation (ambientSum.{u} val)) x y
    rw [labelEvaluation_action] at h₁
    have h₂ := MarkedSimplicialPresheafDiagram.restrict_obj_action Φ
      ambientMarkedEvaluation.{u} x y
    have h₃ : (Φ ≫ ambientInclusion.{u} val).map x y = Φ.map x y := Category.comp_id _
    have h₄ := h₁.trans (congrArg₂ (fun a b ↦ a ▷ (ambientMarkedValue (Φ.obj y)).obj ≫ b) h₃
      (ambientInclusion_eval val (Φ.obj x) (Φ.obj y)))
    exact (Category.comp_id _).trans ((h₄.trans h₂.symm).trans ((congrArg (· ≫
      ((MarkedSimplicialPresheafDiagram.restrict Φ).obj
        ambientMarkedEvaluation.{u}).diagram.presheaf.action x y)
      (MonoidalCategory.whiskerLeft_id (x ⟶[SSet.{u + 1}] y)
        (ambientMarkedValue (Φ.obj y)).obj)).trans (Category.id_comp _)).symm)

/-- The enlarged family consists of quasicategories with the equivalences marked if the added
family does. -/
theorem isNaturallyMarked_ambientSum (hval : ∀ t, (val t).IsNaturallyMarked)
    (t : SmallQuasicategory.{u} ⊕ T) : (ambientSum.{u} val t).IsNaturallyMarked := by
  rcases t with C | t
  · exact ⟨(SSet.uliftFunctor.{u + 1, u}).obj C.1, (quasicategory_ulift_iff C.1).2 C.2, rfl⟩
  · exact hval t

private theorem ambientInclusion_labelMap (Φ : B ⟶ ambientOppositeQuasicategories.{u})
    (R : MarkedSimplicialPresheafDiagram B)
    (a : R ⟶ (MarkedSimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{u})
    (x y : B) :
    (diagramLabel smallQuasicategoryMarkedValue.{u} R).map x y ▷ (R.value y).obj ≫
        labelEval (val := ambientSum.{u} R.value)
          (valueLabel smallQuasicategoryMarkedValue.{u} R x)
          (valueLabel smallQuasicategoryMarkedValue.{u} R y) ≫
        (MarkedSimplicialPresheafDiagram.component a x).hom =
      ((Φ ≫ ambientInclusion.{u} R.value).map x y ⊗ₘ
        (MarkedSimplicialPresheafDiagram.component a y).hom) ≫
        labelEval (val := ambientSum.{u} R.value)
          ((ambientInclusion.{u} R.value).obj (Φ.obj x))
          ((ambientInclusion.{u} R.value).obj (Φ.obj y)) := by
  have h₁ : (diagramLabel smallQuasicategoryMarkedValue.{u} R).map x y ▷ (R.value y).obj ≫
      labelEval (val := ambientSum.{u} R.value)
        (valueLabel smallQuasicategoryMarkedValue.{u} R x)
        (valueLabel smallQuasicategoryMarkedValue.{u} R y) = R.diagram.presheaf.action x y :=
    labelHom_eval (x := valueLabel smallQuasicategoryMarkedValue.{u} R x)
      (y := valueLabel smallQuasicategoryMarkedValue.{u} R y)
      (K := x ⟶[SSet.{u + 1}] y) (R.action x y)
  have h₂ := SimplicialPresheaf.Transformation.action_naturality a.hom x y
  have h₃ := MarkedSimplicialPresheafDiagram.restrict_obj_action Φ
    ambientMarkedEvaluation.{u} x y
  have h₄ : (Φ ≫ ambientInclusion.{u} R.value).map x y = Φ.map x y := Category.comp_id _
  have h₅ := ambientInclusion_eval R.value (Φ.obj x) (Φ.obj y)
  have h₆ := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
    (MarkedSimplicialPresheafDiagram.component a x).hom) h₁).trans
      (h₂.trans (congrArg (_ ≫ ·) h₃)))
  rw [h₅, h₄]
  refine h₆.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_))
  exact (tensorHom_def' (Φ.map x y) (MarkedSimplicialPresheafDiagram.component a y).hom).symm

/-- Two functors to the ambient category whose diagrams receive pointwise categorical equivalences
from a common diagram of naturally marked quasicategories induce homotopic maps on coherent
nerves. -/
theorem areHomotopic_nerve_of_common_diagram (Φ₀ Φ₁ : B ⟶ ambientOppositeQuasicategories.{u})
    (R : MarkedSimplicialPresheafDiagram B) (hR : ∀ b, (R.value b).IsNaturallyMarked)
    (a₀ : R ⟶ (MarkedSimplicialPresheafDiagram.restrict Φ₀).obj ambientMarkedEvaluation.{u})
    (a₁ : R ⟶ (MarkedSimplicialPresheafDiagram.restrict Φ₁).obj ambientMarkedEvaluation.{u})
    (h₀ : ∀ b, SimplicialMap.IsCategoricalEquivalence
      (MarkedSimplicialPresheafDiagram.component a₀ b).hom)
    (h₁ : ∀ b, SimplicialMap.IsCategoricalEquivalence
      (MarkedSimplicialPresheafDiagram.component a₁ b).hom) :
    AreHomotopic (simplicialNerveFunctor.map Φ₀) (simplicialNerveFunctor.map Φ₁) := by
  let D := labelCategory (ambientSum.{u} R.value)
  have hval := isNaturallyMarked_ambientSum R.value hR
  have key (Φ : B ⟶ ambientOppositeQuasicategories.{u})
      (a : R ⟶ (MarkedSimplicialPresheafDiagram.restrict Φ).obj ambientMarkedEvaluation.{u})
      (h : ∀ b, SimplicialMap.IsCategoricalEquivalence
        (MarkedSimplicialPresheafDiagram.component a b).hom) :
      AreHomotopic (simplicialNerveFunctor.map Φ ≫
          simplicialNerveFunctor.map (ambientInclusion.{u} R.value))
        (simplicialNerveFunctor.map (diagramLabel smallQuasicategoryMarkedValue.{u} R)) := by
    rw [← Functor.map_comp]
    exact areHomotopic_nerve_of_labelMaps (val := ambientSum.{u} R.value) hval
      (Φ ≫ ambientInclusion.{u} R.value) (diagramLabel smallQuasicategoryMarkedValue.{u} R)
      (fun b ↦ MarkedSimplicialPresheafDiagram.component a b)
      (ambientInclusion_labelMap Φ R a) h
  exact areHomotopic_of_comp_nerve (ambientInclusion.{u} R.value)
    (isIso_ambientInclusion_map R.value) (ambientInclusion_obj_injective R.value)
    ambientOppositeQuasicategories_kanComplex (labelCategory_kanComplex hval)
    ((key Φ₀ a₀ h₀).trans (key Φ₁ a₁ h₁).symm)

end Ambient

end

end HigherToposTheory
