module

public import HigherToposTheory.Chapter2.CoherentDiagramColimits

/-!
# Free enriched simplicial diagrams

The left adjoint to evaluation tensors the actual enriched representable
with a simplicial set.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace HigherToposTheory.SimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : SmallSimplicialCategory.{u}}

/-- Composition acts on the representable coordinate of a free diagram. -/
@[expose] def freeAction (b : B) (K : SSet.{u}) (x y : B) :
    (x ⟶[SSet.{u}] y) ⊗ ((y ⟶[SSet.{u}] b) ⊗ K) ⟶ (x ⟶[SSet.{u}] b) ⊗ K :=
  (α_ _ _ _).inv ≫ eComp SSet.{u} x y b ▷ K

private theorem freeAction_id (b : B) (K : SSet.{u}) (x : B) :
    (λ_ ((x ⟶[SSet.{u}] b) ⊗ K)).inv ≫ eId SSet.{u} x ▷ ((x ⟶[SSet.{u}] b) ⊗ K) ≫ freeAction b K x x =
      𝟙 _ := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, k⟩
  apply Prod.ext
  · change (eComp SSet.{u} x x b).app d ⟨(eId SSet.{u} x).app d PUnit.unit, h⟩ = h
    exact ConcreteCategory.congr_hom (congr_app (e_id_comp SSet.{u} x b) d) h
  · rfl

private theorem freeAction_comp (b : B) (K : SSet.{u}) (x y z : B) :
    (α_ ((x ⟶[SSet.{u}] y)) ((y ⟶[SSet.{u}] z)) ((z ⟶[SSet.{u}] b) ⊗ K)).inv ≫ eComp SSet.{u} x y z ▷ _ ≫
      freeAction b K x z = (x ⟶[SSet.{u}] y) ◁ freeAction b K y z ≫ freeAction b K x y := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, g, f, k⟩
  apply Prod.ext
  · change (eComp SSet.{u} x z b).app d ⟨(eComp SSet.{u} x y z).app d ⟨h, g⟩, f⟩ =
      (eComp SSet.{u} x y b).app d ⟨h, (eComp SSet.{u} y z b).app d ⟨g, f⟩⟩
    exact ConcreteCategory.congr_hom (congr_app (e_assoc SSet.{u} x y z b) d) ⟨h, g, f⟩
  · rfl

/-- The value of the free diagram at `x` is the enriched Hom into `b` times `K`. -/
@[expose] def freeObject (b : B) (K : SSet.{u}) : SimplicialPresheafDiagram B :=
  ⟨SimplicialPresheaf.ofAction (fun x ↦ (x ⟶[SSet.{u}] b) ⊗ K) (freeAction b K)
    (by exact freeAction_id b K) (by exact freeAction_comp b K)⟩

private theorem freeObject_action (b : B) (K : SSet.{u}) (x y : B) :
    (freeObject b K).presheaf.action x y = freeAction b K x y :=
  SimplicialPresheaf.ofAction_action (fun x ↦ (x ⟶[SSet.{u}] b) ⊗ K) (freeAction b K)
    (freeAction_id b K) (freeAction_comp b K) x y

/-- The free enriched diagram on a simplicial set at the specified object. -/
@[expose] def free (b : B) : SSet.{u} ⥤ SimplicialPresheafDiagram B where
  obj := freeObject b
  map {K L} f := SimplicialPresheaf.Transformation.ofAction
    (P := (freeObject b K).presheaf) (Q := (freeObject b L).presheaf) (fun x ↦ (x ⟶[SSet.{u}] b) ◁ f) (fun x y ↦ by
    rw [freeObject_action, freeObject_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, g, k⟩
    rfl)
  map_id _ := by
    apply hom_ext
    intro x
    rw [component_id]
    simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction, whiskerLeft_id]
    rfl
  map_comp f g := by
    apply hom_ext
    intro x
    rw [component_comp]
    simp only [component, SimplicialPresheaf.Transformation.mapValue_ofAction, whiskerLeft_comp]

/-- The component of a free diagram map uses the original enriched Hom. -/
theorem free_map_component (b : B) {K L : SSet.{u}} (f : K ⟶ L) (x : B) :
    component ((free b).map f) x = (x ⟶[SSet.{u}] b) ◁ f :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def freeInclusion (b : B) (K : SSet.{u}) : K ⟶ (freeObject b K).presheaf.value b :=
  (λ_ K).inv ≫ eId SSet.{u} b ▷ K

private def freeExtend (b : B) {K : SSet.{u}} {F : SimplicialPresheafDiagram B}
    (f : K ⟶ F.presheaf.value b) : (free b).obj K ⟶ F :=
  SimplicialPresheaf.Transformation.ofAction (P := (freeObject b K).presheaf) (Q := F.presheaf)
    (fun x ↦ (x ⟶[SSet.{u}] b) ◁ f ≫ F.presheaf.action x b) (fun x y ↦ by
    rw [freeObject_action]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, g, k⟩
    exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_comp x y b) d)
      ⟨h, g, f.app d k⟩)

private theorem freeExtend_component (b : B) {K : SSet.{u}} {F : SimplicialPresheafDiagram B}
    (f : K ⟶ F.presheaf.value b) (x : B) :
    component (freeExtend b f) x = (x ⟶[SSet.{u}] b) ◁ f ≫ F.presheaf.action x b :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

private def freeHomEquiv (b : B) (K : SSet.{u}) (F : SimplicialPresheafDiagram B) :
    ((free b).obj K ⟶ F) ≃ (K ⟶ (valueFunctor b).obj F) where
  toFun g := freeInclusion b K ≫ component g b
  invFun := freeExtend b
  left_inv g := by
    apply hom_ext
    intro x
    rw [freeExtend_component]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨h, k⟩
    have hNat := SimplicialPresheaf.Transformation.action_naturality g x b
    change (freeObject b K).presheaf.action x b ≫ component g x =
      (x ⟶[SSet.{u}] b) ◁ component g b ≫ F.presheaf.action x b at hNat
    rw [freeObject_action] at hNat
    have eq := ConcreteCategory.congr_hom (congr_app hNat d) ⟨h, (eId SSet.{u} b).app d PUnit.unit, k⟩
    change (component g x).app d ⟨(eComp SSet.{u} x b b).app d ⟨h, (eId SSet.{u} b).app d PUnit.unit⟩, k⟩ = _ at eq
    rw [show (eComp SSet.{u} x b b).app d ⟨h, (eId SSet.{u} b).app d PUnit.unit⟩ = h from
      ConcreteCategory.congr_hom (congr_app (e_comp_id SSet.{u} x b) d) h] at eq
    exact eq.symm
  right_inv f := by
    change freeInclusion b K ≫ component (freeExtend b f) b = f
    rw [freeExtend_component]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro k
    exact ConcreteCategory.congr_hom (congr_app (F.presheaf.action_id b) d) (f.app d k)

/-- The free enriched diagram is left adjoint to evaluation on the same object. -/
def freeAdjunction (b : B) : free b ⊣ valueFunctor b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := freeHomEquiv b
      homEquiv_naturality_left_symm := fun f g ↦ by
        change freeExtend b (f ≫ g) = (free b).map f ≫ freeExtend b g
        apply hom_ext
        intro x
        rw [component_comp, free_map_component, freeExtend_component, freeExtend_component,
          ← Category.assoc, ← whiskerLeft_comp]
      homEquiv_naturality_right := fun f g ↦ by
        change freeInclusion b _ ≫ component (f ≫ g) b =
          (freeInclusion b _ ≫ component f b) ≫ component g b
        rw [component_comp, Category.assoc] }

end

end HigherToposTheory.SimplicialPresheafDiagram
