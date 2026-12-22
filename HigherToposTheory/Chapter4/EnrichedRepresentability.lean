module

public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Representable functors in enriched category theory

[HTT Definition 4.4.4.1, p. 300](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=318)
treats a contravariant functor `G` from a category enriched over a closed monoidal
category `V` to `V`. The displayed comparison uses only the maps
`Map(X, C) ⊗ G(C) ⟶ G(X)`. We record such a family, with its unit and composition
laws, as `ContravariantHomAction`. This needs neither internal Homs nor a braiding.
When `V` is closed and braided, `contravariantHomActionEquiv` identifies these families
with Mathlib's enriched functors `EnrichedFunctor V Cᵒᵖ V`. The braiding is what Mathlib
uses to enrich `Cᵒᵖ`, and internal Homs enrich `V`.

Composition is written in Mathlib's order `Map(X, Y) ⊗ Map(Y, Z) ⟶ Map(X, Z)`, so the
factors of the displayed comparison occur in the order of the book.

Remark 4.4.4.3 asks for the dual notion. `CovariantHomAction` has action maps
`G(X) ⊗ Map(X, Y) ⟶ G(Y)`, and `IsEnrichedCorepresentedBy` is stated for
covariant enriched functors over any closed monoidal category. A functor on `Cᵒᵖ` is
represented by a pair in the sense of 4.4.4.1 exactly when it is corepresented by that pair
as a covariant functor on `Cᵒᵖ`.
-/

public section

universe v u v' u' w w'

open CategoryTheory MonoidalCategory Opposite BraidedCategory

namespace HigherToposTheory

section Actions

variable (V : Type u) [Category.{v} V] [MonoidalCategory V]
  (C : Type w) [EnrichedCategory V C]

/-- A covariant action of the Hom objects of a `V`-category on a family of objects of `V`. -/
@[ext]
structure CovariantHomAction where
  /-- The value at an object. -/
  obj : C → V
  /-- The action of a Hom object. -/
  act (x y : C) : obj x ⊗ (x ⟶[V] y) ⟶ obj y
  /-- Identities act trivially. -/
  id_act (x : C) : obj x ◁ eId V x ≫ act x x = (ρ_ (obj x)).hom
  /-- Composites act successively. -/
  comp_act (x y z : C) : obj x ◁ eComp V x y z ≫ act x z =
    (α_ _ _ _).inv ≫ act x y ▷ (y ⟶[V] z) ≫ act y z

/-- A contravariant action of the Hom objects of a `V`-category on a family of objects
of `V`. It has the maps used in HTT Definition 4.4.4.1. -/
@[ext]
structure ContravariantHomAction where
  /-- The value at an object. -/
  obj : C → V
  /-- The action of a Hom object. -/
  act (x y : C) : (x ⟶[V] y) ⊗ obj y ⟶ obj x
  /-- Identities act trivially. -/
  id_act (x : C) : eId V x ▷ obj x ≫ act x x = (λ_ (obj x)).hom
  /-- Composites act successively. -/
  comp_act (x y z : C) : eComp V x y z ▷ obj z ≫ act x z =
    (α_ _ _ _).hom ≫ (x ⟶[V] y) ◁ act y z ≫ act x y

attribute [reassoc] CovariantHomAction.id_act CovariantHomAction.comp_act
  ContravariantHomAction.id_act ContravariantHomAction.comp_act

end Actions

section Representability

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type w} [EnrichedCategory V C]

namespace ContravariantHomAction

variable (G : ContravariantHomAction V C) {c : C} (η : 𝟙_ V ⟶ G.obj c)

/-- The comparison `Map(X, C) ≅ Map(X, C) ⊗ 𝟙 ⟶ Map(X, C) ⊗ G(C) ⟶ G(X)`. -/
@[expose] def representingMap (x : C) : (x ⟶[V] c) ⟶ G.obj x :=
  (ρ_ _).inv ≫ (x ⟶[V] c) ◁ η ≫ G.act x c

/-- The pair `(c, η)` represents the action `G`. -/
@[expose] def IsRepresentedBy : Prop := ∀ x : C, IsIso (G.representingMap η x)

/-- The action is represented by some pair. -/
@[expose] def IsRepresentable : Prop :=
  ∃ (c : C) (η : 𝟙_ V ⟶ G.obj c), G.IsRepresentedBy η

/-- The representing map at the chosen object sends the identity to the chosen point. -/
@[reassoc (attr := simp)]
theorem eId_representingMap : eId V c ≫ G.representingMap η c = η := by
  rw [representingMap, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, G.id_act,
    leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

/-- The representing maps commute with the action of Hom objects. -/
theorem representingMap_naturality (x y : C) :
    (x ⟶[V] y) ◁ G.representingMap η y ≫ G.act x y =
      eComp V x y c ≫ G.representingMap η x := by
  simp only [representingMap, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, G.comp_act]
  simp

/-- The composite of the points given by two representing pairs is the identity. -/
private theorem points_comp {d : C} {θ : 𝟙_ V ⟶ G.obj d} (hη : G.IsRepresentedBy η)
    (f : 𝟙_ V ⟶ (c ⟶[V] d)) (hf : f ≫ G.representingMap θ c = η)
    (g : 𝟙_ V ⟶ (d ⟶[V] c)) (hg : g ≫ G.representingMap η d = θ) :
    (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V c d c = eId V c := by
  let := hη c
  rw [← cancel_mono (G.representingMap η c), eId_representingMap, Category.assoc, Category.assoc,
    ← representingMap_naturality, tensorHom_def, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hg, ← hf, representingMap,
    unitors_inv_equal, rightUnitor_inv_naturality_assoc]

/-- Two pairs representing the same action have isomorphic objects in the underlying
category, by the isomorphism whose point is sent to the chosen point of the first pair.
This justifies speaking of the object that represents a functor (HTT Remark 4.4.4.2). -/
theorem exists_iso_of_isRepresentedBy {d : C} (θ : 𝟙_ V ⟶ G.obj d)
    (hη : G.IsRepresentedBy η) (hθ : G.IsRepresentedBy θ) :
    ∃ e : ForgetEnrichment.of V c ≅ ForgetEnrichment.of V d,
      ForgetEnrichment.homTo V e.hom ≫ G.representingMap θ c = η := by
  let := hη d
  let := hθ c
  let f : 𝟙_ V ⟶ (c ⟶[V] d) := η ≫ inv (G.representingMap θ c)
  let g : 𝟙_ V ⟶ (d ⟶[V] c) := θ ≫ inv (G.representingMap η d)
  have hf : f ≫ G.representingMap θ c = η := by simp [f]
  have hg : g ≫ G.representingMap η d = θ := by simp [g]
  refine ⟨⟨ForgetEnrichment.homOf V f, ForgetEnrichment.homOf V g, ?_, ?_⟩, hf⟩
  · change ForgetEnrichment.homTo V (ForgetEnrichment.homOf V f ≫ ForgetEnrichment.homOf V g) =
      ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V c))
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc]
    exact points_comp G η hη f hf g hg
  · change ForgetEnrichment.homTo V (ForgetEnrichment.homOf V g ≫ ForgetEnrichment.homOf V f) =
      ForgetEnrichment.homTo V (𝟙 (ForgetEnrichment.of V d))
    rw [ForgetEnrichment.homTo_comp, ForgetEnrichment.homTo_id, Category.assoc]
    exact points_comp G θ hθ g hg f hf

/-- The action by composition on the Homs into a fixed object. -/
@[expose, simps] def homInto (c : C) : ContravariantHomAction V C where
  obj x := x ⟶[V] c
  act x y := eComp V x y c
  id_act x := by
    rw [← cancel_epi (λ_ (x ⟶[V] c)).inv, e_id_comp, Iso.inv_hom_id]
  comp_act x y z := (e_assoc' V x y z c).symm

theorem representingMap_homInto (c x : C) :
    (homInto (V := V) c).representingMap (eId V c) x = 𝟙 _ := e_comp_id V x c

/-- The Homs into `c` are represented by `c` and its identity. -/
theorem homInto_isRepresentedBy (c : C) : (homInto (V := V) c).IsRepresentedBy (eId V c) :=
  fun x ↦ representingMap_homInto (V := V) c x ▸ inferInstanceAs (IsIso (𝟙 (x ⟶[V] c)))

section Transport

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] (F : V ⥤ W) [F.LaxMonoidal]

open Functor.LaxMonoidal

/-- Apply a lax monoidal functor to the values and to the enrichment. -/
@[expose] def transport : ContravariantHomAction W (TransportEnrichment F C) where
  obj := fun x : C ↦ F.obj (G.obj x)
  act := fun x y : C ↦ μ F _ _ ≫ F.map (G.act x y)
  id_act := fun x : C ↦ by
    change (ε F ≫ F.map (eId V x)) ▷ F.obj (G.obj x) ≫ μ F _ _ ≫ F.map (G.act x x) = _
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      ← F.map_comp, G.id_act, left_unitality]
  comp_act := fun x y z : C ↦ by
    change (μ F _ _ ≫ F.map (eComp V x y z)) ▷ F.obj (G.obj z) ≫ μ F _ _ ≫ F.map (G.act x z) =
      (α_ _ _ _).hom ≫ F.obj (x ⟶[V] y) ◁ (μ F _ _ ≫ F.map (G.act y z)) ≫
        μ F _ _ ≫ F.map (G.act x y)
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
      ← F.map_comp, G.comp_act, F.map_comp, F.map_comp, associativity_assoc,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc]

/-- The representing map after transport is the image of the representing map. -/
theorem representingMap_transport (x : C) :
    (G.transport F).representingMap (C := TransportEnrichment F C) (c := c)
        (ε F ≫ F.map η) x = F.map (G.representingMap η x) := by
  change (ρ_ (F.obj (x ⟶[V] c))).inv ≫ F.obj (x ⟶[V] c) ◁ (ε F ≫ F.map η) ≫
    μ F _ _ ≫ F.map (G.act x c) = _
  rw [representingMap, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    μ_natural_right_assoc, right_unitality_inv_assoc, F.map_comp, F.map_comp]

/-- Representability by the image of a pair is tested on the images of the representing maps. -/
theorem transport_isRepresentedBy_iff :
    (G.transport F).IsRepresentedBy (C := TransportEnrichment F C) (c := c) (ε F ≫ F.map η) ↔
      ∀ x : C, IsIso (F.map (G.representingMap η x)) :=
  forall_congr' fun x : C ↦ iff_of_eq
    (congrArg (fun f ↦ IsIso f) (G.representingMap_transport η F x))

end Transport

end ContravariantHomAction

namespace CovariantHomAction

variable (G : CovariantHomAction V C) {c : C} (η : 𝟙_ V ⟶ G.obj c)

/-- The comparison `Map(C, X) ≅ 𝟙 ⊗ Map(C, X) ⟶ G(C) ⊗ Map(C, X) ⟶ G(X)`. -/
@[expose] def corepresentingMap (x : C) : (c ⟶[V] x) ⟶ G.obj x :=
  (λ_ _).inv ≫ η ▷ (c ⟶[V] x) ≫ G.act c x

/-- The pair `(c, η)` corepresents the action `G`. -/
@[expose] def IsCorepresentedBy : Prop := ∀ x : C, IsIso (G.corepresentingMap η x)

/-- The action is corepresented by some pair. -/
@[expose] def IsCorepresentable : Prop :=
  ∃ (c : C) (η : 𝟙_ V ⟶ G.obj c), G.IsCorepresentedBy η

/-- The action by composition on the Homs out of a fixed object. -/
@[expose, simps] def homOutOf (c : C) : CovariantHomAction V C where
  obj x := c ⟶[V] x
  act x y := eComp V c x y
  id_act x := by
    rw [← cancel_epi (ρ_ (c ⟶[V] x)).inv, e_comp_id, Iso.inv_hom_id]
  comp_act x y z := (e_assoc V c x y z).symm

/-- The Homs out of `c` are corepresented by `c` and its identity. -/
theorem homOutOf_isCorepresentedBy (c : C) : (homOutOf (V := V) c).IsCorepresentedBy (eId V c) :=
  fun x ↦ by
    have h : (homOutOf (V := V) c).corepresentingMap (eId V c) x = 𝟙 _ := e_id_comp V c x
    exact h ▸ inferInstanceAs (IsIso (𝟙 (c ⟶[V] x)))

section Transport

variable {W : Type u'} [Category.{v'} W] [MonoidalCategory W] (F : V ⥤ W) [F.LaxMonoidal]

open Functor.LaxMonoidal

/-- Apply a lax monoidal functor to the values and to the enrichment. -/
@[expose] def transport : CovariantHomAction W (TransportEnrichment F C) where
  obj := fun x : C ↦ F.obj (G.obj x)
  act := fun x y : C ↦ μ F _ _ ≫ F.map (G.act x y)
  id_act := fun x : C ↦ by
    change F.obj (G.obj x) ◁ (ε F ≫ F.map (eId V x)) ≫ μ F _ _ ≫ F.map (G.act x x) = _
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← F.map_comp, G.id_act, right_unitality]
  comp_act := fun x y z : C ↦ by
    change F.obj (G.obj x) ◁ (μ F _ _ ≫ F.map (eComp V x y z)) ≫ μ F _ _ ≫ F.map (G.act x z) =
      (α_ _ _ _).inv ≫ (μ F _ _ ≫ F.map (G.act x y)) ▷ F.obj (y ⟶[V] z) ≫
        μ F _ _ ≫ F.map (G.act y z)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
      ← F.map_comp, G.comp_act, F.map_comp, F.map_comp, associativity_inv_assoc,
      comp_whiskerRight, Category.assoc, μ_natural_left_assoc]

/-- The corepresenting map after transport is the image of the corepresenting map. -/
theorem corepresentingMap_transport (x : C) :
    (G.transport F).corepresentingMap (C := TransportEnrichment F C) (c := c)
        (ε F ≫ F.map η) x = F.map (G.corepresentingMap η x) := by
  change (λ_ (F.obj (c ⟶[V] x))).inv ≫ (ε F ≫ F.map η) ▷ F.obj (c ⟶[V] x) ≫
    μ F _ _ ≫ F.map (G.act c x) = _
  rw [corepresentingMap, comp_whiskerRight, Category.assoc,
    μ_natural_left_assoc, left_unitality_inv_assoc, F.map_comp, F.map_comp]

/-- Corepresentability by the image of a pair is tested on the images of the
corepresenting maps. -/
theorem transport_isCorepresentedBy_iff :
    (G.transport F).IsCorepresentedBy (C := TransportEnrichment F C) (c := c) (ε F ≫ F.map η) ↔
      ∀ x : C, IsIso (F.map (G.corepresentingMap η x)) :=
  forall_congr' fun x : C ↦ iff_of_eq
    (congrArg (fun f ↦ IsIso f) (G.corepresentingMap_transport η F x))

end Transport

end CovariantHomAction

end Representability

section Opposite

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  {C : Type w} [EnrichedCategory V C]

private theorem braiding_comp_braiding (A B D : V) :
    (β_ A (B ⊗ D)).hom ≫ (β_ B D).hom ▷ A ≫ (α_ D B A).hom =
      (α_ A B D).inv ≫ (β_ A B).hom ▷ D ≫ (β_ (B ⊗ A) D).hom := by
  simp

/-- A contravariant action on `C` is a covariant action on `Cᵒᵖ`. The braiding exchanges
the Hom object with the value. -/
@[expose] def ContravariantHomAction.toOpposite (G : ContravariantHomAction V C) :
    CovariantHomAction V Cᵒᵖ where
  obj x := G.obj x.unop
  act x y := (β_ (G.obj x.unop) (y.unop ⟶[V] x.unop)).hom ≫ G.act y.unop x.unop
  id_act x := by
    change _ ◁ eId V x.unop ≫ (β_ (G.obj x.unop) (x.unop ⟶[V] x.unop)).hom ≫ _ = _
    rw [braiding_naturality_right_assoc, G.id_act, braiding_leftUnitor]
  comp_act x y z := by
    change _ ◁ ((β_ (y.unop ⟶[V] x.unop) (z.unop ⟶[V] y.unop)).hom ≫
      eComp V z.unop y.unop x.unop) ≫ (β_ (G.obj x.unop) (z.unop ⟶[V] x.unop)).hom ≫ _ =
      (α_ (G.obj x.unop) (y.unop ⟶[V] x.unop) (z.unop ⟶[V] y.unop)).inv ≫
        ((β_ (G.obj x.unop) (y.unop ⟶[V] x.unop)).hom ≫ G.act y.unop x.unop) ▷
          (z.unop ⟶[V] y.unop) ≫ _
    rw [braiding_naturality_right_assoc, comp_whiskerRight_assoc, G.comp_act,
      comp_whiskerRight_assoc, braiding_naturality_left_assoc]
    have h := braiding_comp_braiding (G.obj x.unop) (y.unop ⟶[V] x.unop) (z.unop ⟶[V] y.unop)
    have h' := congrArg (· ≫ (z.unop ⟶[V] y.unop) ◁ G.act y.unop x.unop ≫ G.act z.unop y.unop) h
    simpa only [Category.assoc] using h'

/-- A covariant action on `Cᵒᵖ` is a contravariant action on `C`. -/
@[expose] def CovariantHomAction.ofOpposite (G : CovariantHomAction V Cᵒᵖ) :
    ContravariantHomAction V C where
  obj x := G.obj (op x)
  act x y := (β_ (G.obj (op y)) (x ⟶[V] y)).inv ≫ G.act (op y) (op x)
  id_act x := by
    have h := G.id_act (op x)
    change _ ◁ eId V x ≫ _ = _ at h
    rw [← cancel_epi (β_ (G.obj (op x)) (𝟙_ V)).hom,
      ← braiding_naturality_right_assoc, Iso.hom_inv_id_assoc, h, braiding_leftUnitor]
  comp_act x y z := by
    have h := G.comp_act (op z) (op y) (op x)
    change _ ◁ ((β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ eComp V x y z) ≫ G.act (op z) (op x) =
      (α_ (G.obj (op z)) (y ⟶[V] z) (x ⟶[V] y)).inv ≫ G.act (op z) (op y) ▷ (x ⟶[V] y) ≫
        G.act (op y) (op x) at h
    rw [← cancel_epi ((β_ (G.obj (op z)) ((y ⟶[V] z) ⊗ (x ⟶[V] y))).hom ≫
      (β_ (y ⟶[V] z) (x ⟶[V] y)).hom ▷ G.obj (op z))]
    have hl := braiding_naturality_right_assoc (G.obj (op z))
      ((β_ (y ⟶[V] z) (x ⟶[V] y)).hom ≫ eComp V x y z)
      ((β_ (G.obj (op z)) (x ⟶[V] z)).inv ≫ G.act (op z) (op x))
    rw [Iso.hom_inv_id_assoc, h, comp_whiskerRight, Category.assoc] at hl
    have hr := congrArg (· ≫ (x ⟶[V] y) ◁ ((β_ (G.obj (op z)) (y ⟶[V] z)).inv ≫
      G.act (op z) (op y)) ≫ (β_ (G.obj (op y)) (x ⟶[V] y)).inv ≫ G.act (op y) (op x))
      (braiding_comp_braiding (G.obj (op z)) (y ⟶[V] z) (x ⟶[V] y))
    simp only [Category.assoc] at hr ⊢
    rw [← hl, hr, ← braiding_naturality_left_assoc, Iso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, Iso.hom_inv_id_assoc]

/-- Contravariant actions on `C` are the same as covariant actions on `Cᵒᵖ`. -/
@[expose] def contravariantHomActionOppositeEquiv :
    ContravariantHomAction V C ≃ CovariantHomAction V Cᵒᵖ where
  toFun := ContravariantHomAction.toOpposite
  invFun := CovariantHomAction.ofOpposite
  left_inv G := ContravariantHomAction.ext rfl (heq_of_eq (by
    funext x y
    exact Iso.inv_hom_id_assoc _ _))
  right_inv G := CovariantHomAction.ext rfl (heq_of_eq (by
    funext x y
    exact Iso.hom_inv_id_assoc _ _))

/-- The two comparison maps agree under passage to the opposite. -/
theorem ContravariantHomAction.corepresentingMap_toOpposite (G : ContravariantHomAction V C)
    {c : C} (η : 𝟙_ V ⟶ G.obj c) (x : C) :
    G.toOpposite.corepresentingMap (c := op c) η (op x) = G.representingMap η x := by
  change (λ_ (x ⟶[V] c)).inv ≫ η ▷ (x ⟶[V] c) ≫ (β_ (G.obj c) (x ⟶[V] c)).hom ≫ G.act x c = _
  rw [braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]
  rfl

/-- Representability is corepresentability on the opposite category. -/
theorem ContravariantHomAction.toOpposite_isCorepresentedBy_iff (G : ContravariantHomAction V C)
    {c : C} (η : 𝟙_ V ⟶ G.obj c) :
    G.toOpposite.IsCorepresentedBy (c := op c) η ↔ G.IsRepresentedBy η :=
  ⟨fun h x ↦ G.corepresentingMap_toOpposite η x ▸ h (op x),
    fun h x ↦ (G.corepresentingMap_toOpposite η x.unop).symm ▸ h x.unop⟩

end Opposite

section Closed

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  {C : Type w} [EnrichedCategory V C]

open scoped MonoidalClosed
open MonoidalClosed (curry uncurry)

omit [EnrichedCategory V C] in
private theorem uncurry_tensor_comp {A B D X Y : V} (f : X ⟶ (ihom A).obj B)
    (g : Y ⟶ (ihom B).obj D) :
    A ◁ (f ⊗ₘ g) ≫ uncurry (eComp V A B D) =
      (α_ A X Y).inv ≫ uncurry f ▷ Y ≫ uncurry g := by
  change A ◁ (f ⊗ₘ g) ≫ uncurry (MonoidalClosed.comp A B D) = _
  rw [MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose_eq,
    MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  simp only [tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc,
    comp_whiskerRight, ← whisker_exchange_assoc]
  simp

/-- An enriched functor to a closed monoidal category is a covariant action, by the
adjunction between the tensor product and internal Homs. -/
@[expose]
def covariantHomActionEquiv : EnrichedFunctor V C V ≃ CovariantHomAction V C where
  toFun G :=
    { obj := G.obj
      act x y := uncurry (G.map x y)
      id_act x := by
        rw [← MonoidalClosed.uncurry_natural_left, G.map_id]
        exact MonoidalClosed.uncurry_curry _
      comp_act x y z := by
        rw [← MonoidalClosed.uncurry_natural_left, G.map_comp, MonoidalClosed.uncurry_natural_left]
        exact uncurry_tensor_comp _ _ }
  invFun G :=
    { obj := G.obj
      map x y := curry (G.act x y)
      map_id x := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, G.id_act]
        exact (MonoidalClosed.uncurry_curry _).symm
      map_comp x y z := by
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, G.comp_act,
          MonoidalClosed.uncurry_natural_left]
        exact ((uncurry_tensor_comp _ _).trans (by simp only [MonoidalClosed.uncurry_curry])).symm }
  left_inv G := EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ by simp
  right_inv G := by ext <;> simp

/-- The comparison map of a covariant enriched functor and a point `η` of its value at `c`:
`Map(C, X) ≅ 𝟙 ⊗ Map(C, X) ⟶ G(C) ⊗ Map(C, X) ⟶ G(X)`. -/
@[expose] def enrichedCorepresentingMap (G : EnrichedFunctor V C V) {c : C} (η : 𝟙_ V ⟶ G.obj c)
    (x : C) : (c ⟶[V] x) ⟶ G.obj x :=
  (λ_ _).inv ≫ η ▷ (c ⟶[V] x) ≫ uncurry (G.map c x)

/-- **HTT Remark 4.4.4.3.** The pair `(c, η)` corepresents the enriched functor `G`. -/
@[expose] def IsEnrichedCorepresentedBy (G : EnrichedFunctor V C V) (c : C)
    (η : 𝟙_ V ⟶ G.obj c) : Prop :=
  ∀ x : C, IsIso (enrichedCorepresentingMap G η x)

/-- The enriched functor is corepresented by some pair. -/
@[expose] def IsEnrichedCorepresentable (G : EnrichedFunctor V C V) : Prop :=
  ∃ (c : C) (η : 𝟙_ V ⟶ G.obj c), IsEnrichedCorepresentedBy G c η

theorem covariantHomActionEquiv_isCorepresentedBy_iff (G : EnrichedFunctor V C V) (c : C)
    (η : 𝟙_ V ⟶ G.obj c) :
    (covariantHomActionEquiv G).IsCorepresentedBy η ↔ IsEnrichedCorepresentedBy G c η :=
  Iff.rfl

/-- The enriched functor `Map(C, -)`. -/
@[expose] def enrichedHomOutOf (c : C) : EnrichedFunctor V C V :=
  covariantHomActionEquiv.symm (CovariantHomAction.homOutOf c)

/-- The functor `Map(C, -)` is corepresented by `C` and its identity. -/
theorem enrichedHomOutOf_isCorepresentedBy (c : C) :
    IsEnrichedCorepresentedBy (enrichedHomOutOf (V := V) c) c (eId V c) := by
  intro x
  change IsIso ((λ_ (c ⟶[V] x)).inv ≫ eId V c ▷ (c ⟶[V] x) ≫ uncurry (curry (eComp V c c x)))
  rw [MonoidalClosed.uncurry_curry]
  exact CovariantHomAction.homOutOf_isCorepresentedBy (V := V) c x

section Braided

variable [BraidedCategory V]

omit [MonoidalClosed V] in
private theorem point_whisker_braiding {A : V} (η : 𝟙_ V ⟶ A) (H : V) :
    (λ_ H).inv ≫ η ▷ H = (ρ_ H).inv ≫ H ◁ η ≫ (β_ A H).inv := by
  rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
  simp

/-- A `V`-enriched functor `Cᵒᵖ ⥤ V` is a contravariant action of the Hom objects of `C`. -/
@[expose] def contravariantHomActionEquiv :
    EnrichedFunctor V Cᵒᵖ V ≃ ContravariantHomAction V C :=
  covariantHomActionEquiv.trans contravariantHomActionOppositeEquiv.symm

/-- The comparison map of HTT Definition 4.4.4.1 for an enriched functor `G : Cᵒᵖ ⥤ V`:
`Map(X, C) ≅ Map(X, C) ⊗ 𝟙 ⟶ Map(X, C) ⊗ G(C) ⟶ G(X)`. The last map is adjoint to the action
`Map(X, C) = Mapᵒᵖ(C, X) ⟶ [G(C), G(X)]` of `G`, after exchanging the two factors. -/
@[expose] def enrichedRepresentingMap (G : EnrichedFunctor V Cᵒᵖ V) {c : C}
    (η : 𝟙_ V ⟶ G.obj (op c)) (x : C) : (x ⟶[V] c) ⟶ G.obj (op x) :=
  (ρ_ _).inv ≫ (x ⟶[V] c) ◁ η ≫ (β_ (G.obj (op c)) (x ⟶[V] c)).inv ≫
    uncurry (G.map (op c) (op x))

/-- **HTT Definition 4.4.4.1.** The pair `(c, η)` represents the enriched functor `G`. -/
@[expose] def IsEnrichedRepresentedBy (G : EnrichedFunctor V Cᵒᵖ V) (c : C)
    (η : 𝟙_ V ⟶ G.obj (op c)) : Prop :=
  ∀ x : C, IsIso (enrichedRepresentingMap G η x)

/-- **HTT Definition 4.4.4.1.** The enriched functor `G` is representable. -/
@[expose] def IsEnrichedRepresentable (G : EnrichedFunctor V Cᵒᵖ V) : Prop :=
  ∃ (c : C) (η : 𝟙_ V ⟶ G.obj (op c)), IsEnrichedRepresentedBy G c η

/-- **HTT Remark 4.4.4.2.** The enriched functor `G` is represented by the object `c`. -/
@[expose] def IsEnrichedRepresentedByObject (G : EnrichedFunctor V Cᵒᵖ V) (c : C) : Prop :=
  ∃ η : 𝟙_ V ⟶ G.obj (op c), IsEnrichedRepresentedBy G c η

/-- The definition for enriched functors is the definition for the associated action. -/
theorem contravariantHomActionEquiv_isRepresentedBy_iff (G : EnrichedFunctor V Cᵒᵖ V) (c : C)
    (η : 𝟙_ V ⟶ G.obj (op c)) :
    (contravariantHomActionEquiv G).IsRepresentedBy η ↔ IsEnrichedRepresentedBy G c η :=
  Iff.rfl

/-- The enriched functor of an action is represented by the same pairs. -/
theorem contravariantHomActionEquiv_symm_isRepresentedBy_iff (G : ContravariantHomAction V C)
    (c : C) (η : 𝟙_ V ⟶ G.obj c) :
    IsEnrichedRepresentedBy (contravariantHomActionEquiv.symm G) c η ↔ G.IsRepresentedBy η := by
  refine forall_congr' fun x ↦ ?_
  change IsIso ((ρ_ _).inv ≫ (x ⟶[V] c) ◁ η ≫ (β_ (G.obj c) (x ⟶[V] c)).inv ≫
    uncurry (curry ((β_ (G.obj c) (x ⟶[V] c)).hom ≫ G.act x c))) ↔ _
  rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
  rfl

/-- **HTT Remark 4.4.4.3.** A functor on `Cᵒᵖ` is represented by `(c, η)` exactly when it is
corepresented by this pair as a covariant functor on `Cᵒᵖ`. -/
theorem isEnrichedCorepresentedBy_op_iff (G : EnrichedFunctor V Cᵒᵖ V) (c : C)
    (η : 𝟙_ V ⟶ G.obj (op c)) :
    IsEnrichedCorepresentedBy G (op c) η ↔ IsEnrichedRepresentedBy G c η := by
  have h (x : C) : enrichedCorepresentingMap G η (op x) = enrichedRepresentingMap G η x := by
    have h := congrArg (· ≫ uncurry (G.map (op c) (op x))) (point_whisker_braiding η (x ⟶[V] c))
    simp only [Category.assoc] at h
    exact h
  exact ⟨fun H x ↦ h x ▸ H (op x), fun H x ↦ (h x.unop).symm ▸ H x.unop⟩

/-- An object representing an enriched functor is unique up to isomorphism in the
underlying category. -/
theorem IsEnrichedRepresentedByObject.nonempty_iso {G : EnrichedFunctor V Cᵒᵖ V} {c d : C}
    (hc : IsEnrichedRepresentedByObject G c) (hd : IsEnrichedRepresentedByObject G d) :
    Nonempty (ForgetEnrichment.of V c ≅ ForgetEnrichment.of V d) := by
  obtain ⟨η, hη⟩ := hc
  obtain ⟨θ, hθ⟩ := hd
  obtain ⟨e, -⟩ := (contravariantHomActionEquiv G).exists_iso_of_isRepresentedBy η θ hη hθ
  exact ⟨e⟩

/-- The enriched functor `Map(-, C)`. -/
@[expose] def enrichedHomInto (c : C) : EnrichedFunctor V Cᵒᵖ V :=
  contravariantHomActionEquiv.symm (ContravariantHomAction.homInto c)

/-- The functor `Map(-, C)` is represented by `C` and its identity. -/
theorem enrichedHomInto_isRepresentedBy (c : C) :
    IsEnrichedRepresentedBy (enrichedHomInto (V := V) c) c (eId V c) := by
  intro x
  change IsIso ((ρ_ (x ⟶[V] c)).inv ≫ (x ⟶[V] c) ◁ eId V c ≫
    (β_ (c ⟶[V] c) (x ⟶[V] c)).inv ≫
      uncurry (curry ((β_ (c ⟶[V] c) (x ⟶[V] c)).hom ≫ eComp V x c c)))
  rw [MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc]
  exact ContravariantHomAction.homInto_isRepresentedBy (V := V) c x

end Braided

end Closed

end HigherToposTheory
