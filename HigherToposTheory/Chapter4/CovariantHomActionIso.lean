module

public import HigherToposTheory.Chapter4.EnrichedRepresentability

/-!
# Isomorphisms and cotensors of enriched functors

[HTT Notation 4.4.4.8, p. 301](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319) compares
the functor `F_p` of a constant diagram with `Map(X, -) ^ [K]`, functorially in the enriched
sense. This file has isomorphisms of covariant Hom actions, the action on the internal Homs out
of a fixed object, and the construction of an action from a bijective labelling of the objects.
-/

public section

universe v u w w'

open CategoryTheory MonoidalCategory
open MonoidalClosed (curry uncurry uncurry_curry curry_uncurry)

namespace HigherToposTheory

namespace CovariantHomAction

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] {C : Type w} [EnrichedCategory V C]

/-- An isomorphism of actions, that is, an enriched natural isomorphism. -/
structure Iso (G G' : CovariantHomAction V C) where
  /-- The isomorphism of values. -/
  app (x : C) : G.obj x ≅ G'.obj x
  /-- The isomorphisms commute with the action of Hom objects. -/
  naturality (x y : C) : G.act x y ≫ (app y).hom = (app x).hom ▷ (x ⟶[V] y) ≫ G'.act x y

namespace Iso

variable {G G' G'' : CovariantHomAction V C}

attribute [reassoc] naturality

/-- The inverse isomorphism. -/
@[expose, simps] def symm (e : Iso G G') : Iso G' G where
  app x := (e.app x).symm
  naturality x y := by
    rw [CategoryTheory.Iso.symm_hom, CategoryTheory.Iso.symm_hom,
      CategoryTheory.Iso.comp_inv_eq, Category.assoc, e.naturality,
      inv_hom_whiskerRight_assoc]

/-- Composition of isomorphisms. -/
@[expose, simps] def trans (e : Iso G G') (e' : Iso G' G'') : Iso G G'' where
  app x := e.app x ≪≫ e'.app x
  naturality x y := by
    rw [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.trans_hom, e.naturality_assoc,
      e'.naturality, comp_whiskerRight, Category.assoc]

theorem corepresentingMap_comp (e : Iso G G') {c : C} (η : 𝟙_ V ⟶ G.obj c) (x : C) :
    G.corepresentingMap η x ≫ (e.app x).hom =
      G'.corepresentingMap (η ≫ (e.app c).hom) x := by
  simp only [corepresentingMap, Category.assoc]
  rw [e.naturality, comp_whiskerRight, Category.assoc]

/-- Isomorphic actions are corepresented by corresponding pairs. -/
theorem isCorepresentedBy_iff (e : Iso G G') {c : C} (η : 𝟙_ V ⟶ G.obj c) :
    G'.IsCorepresentedBy (η ≫ (e.app c).hom) ↔ G.IsCorepresentedBy η := by
  refine forall_congr' fun x ↦ ?_
  rw [← corepresentingMap_comp, isIso_comp_right_iff]

theorem isCorepresentedBy_comp_inv_iff (e : Iso G G') {c : C} (η : 𝟙_ V ⟶ G'.obj c) :
    G.IsCorepresentedBy (η ≫ (e.app c).inv) ↔ G'.IsCorepresentedBy η :=
  e.symm.isCorepresentedBy_iff η

end Iso

section Cotensor

variable [MonoidalClosed V] (A : V) (G : CovariantHomAction V C)

/-- The action on the internal Homs `[A, G(x)]`, by evaluation at `A`. -/
def cotensorAct (x y : C) : (ihom A).obj (G.obj x) ⊗ (x ⟶[V] y) ⟶ (ihom A).obj (G.obj y) :=
  curry ((α_ _ _ _).inv ≫ (ihom.ev A).app (G.obj x) ▷ (x ⟶[V] y) ≫ G.act x y)

theorem whiskerLeft_cotensorAct_ev (x y : C) :
    A ◁ G.cotensorAct A x y ≫ (ihom.ev A).app (G.obj y) =
      (α_ _ _ _).inv ≫ (ihom.ev A).app (G.obj x) ▷ (x ⟶[V] y) ≫ G.act x y := by
  rw [cotensorAct, ← MonoidalClosed.uncurry_eq, uncurry_curry]

/-- The action `x ↦ [A, G(x)]`. -/
@[expose] def cotensor : CovariantHomAction V C where
  obj x := (ihom A).obj (G.obj x)
  act := G.cotensorAct A
  id_act x := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, whiskerLeft_cotensorAct_ev, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [G.id_act, rightUnitor_naturality, whiskerLeft_rightUnitor,
      Category.assoc]
  comp_act x y z := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_cotensorAct_ev, whiskerLeft_cotensorAct_ev,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [G.comp_act, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      whiskerLeft_cotensorAct_ev]
    simp

/-- An isomorphism of actions induces one on internal Homs. -/
def Iso.cotensor {G G' : CovariantHomAction V C} (e : Iso G G') :
    Iso (G.cotensor A) (G'.cotensor A) where
  app x := show (ihom A).obj (G.obj x) ≅ (ihom A).obj (G'.obj x) from (ihom A).mapIso (e.app x)
  naturality x y := by
    change G.cotensorAct A x y ≫ (ihom A).map (e.app y).hom =
      (ihom A).map (e.app x).hom ▷ (x ⟶[V] y) ≫ G'.cotensorAct A x y
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
      whiskerLeft_cotensorAct_ev, ihom.ev_naturality, ← Category.assoc,
      whiskerLeft_cotensorAct_ev, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, ihom.ev_naturality]
    simp only [Category.assoc, comp_whiskerRight]
    rw [e.naturality]

theorem Iso.cotensor_app_hom {G G' : CovariantHomAction V C} (e : Iso G G') (x : C) :
    ((e.cotensor A).app x).hom = (ihom A).map (e.app x).hom := by
  rfl

/-- A comparison with the action on internal Homs, given by its evaluation. -/
theorem comp_ihomMap_eq_cotensorAct {x y : C} {A' B D' M D : V} {act' : A' ⊗ B ⟶ D'}
    {f : A' ⟶ (ihom A).obj M} {g : D' ⟶ (ihom A).obj D} {act : M ⊗ B ⟶ D}
    (h : A ◁ (act' ≫ g) ≫ (ihom.ev A).app D =
      (α_ _ _ _).inv ≫ (A ◁ f ≫ (ihom.ev A).app M) ▷ B ≫ act)
    {i : M ⟶ G.obj x} {j : B ⟶ (x ⟶[V] y)} {k : D ⟶ G.obj y}
    (h' : i ▷ B ≫ G.obj x ◁ j ≫ G.act x y = act ≫ k) :
    act' ≫ g ≫ (ihom A).map k =
      (f ≫ (ihom A).map i) ▷ B ≫ (ihom A).obj (G.obj x) ◁ j ≫ G.cotensorAct A x y := by
  have hi : A ◁ (f ≫ (ihom A).map i) ≫ (ihom.ev A).app (G.obj x) =
      (A ◁ f ≫ (ihom.ev A).app M) ≫ i := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality, Category.assoc]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, ← Category.assoc act',
    MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality, reassoc_of% h,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc, whiskerLeft_cotensorAct_ev, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, hi]
  dsimp only [Functor.id_obj, Functor.id_map]
  rw [comp_whiskerRight (A ◁ f ≫ _) i, Category.assoc, h']

end Cotensor

section Labels

variable {Y : Type w'} (φ : Y ≃ C)

private theorem eqToHom_eComp {a b c a' b' c' : C} (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (eqToHom (by rw [ha, hb]) ⊗ₘ eqToHom (by rw [hb, hc])) ≫ eComp V a' b' c' =
      eComp V a b c ≫ eqToHom (by rw [ha, hc]) := by
  subst ha hb hc
  simp

private theorem eId_eqToHom {a a' : C} (ha : a' = a) :
    eId V a ≫ eqToHom (by rw [ha]) = eId V a' := by
  subst ha
  simp

/-- An action given on the labels of the objects. -/
@[expose] def ofLabels (obj : Y → V) (act : ∀ y z, obj y ⊗ (φ y ⟶[V] φ z) ⟶ obj z)
    (id_act : ∀ y, obj y ◁ eId V (φ y) ≫ act y y = (ρ_ (obj y)).hom)
    (comp_act : ∀ x y z, obj x ◁ eComp V (φ x) (φ y) (φ z) ≫ act x z =
      (α_ _ _ _).inv ≫ act x y ▷ (φ y ⟶[V] φ z) ≫ act y z) :
    CovariantHomAction V C where
  obj x := obj (φ.symm x)
  act x y := obj (φ.symm x) ◁ eqToHom (by simp) ≫ act (φ.symm x) (φ.symm y)
  id_act x := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, eId_eqToHom (φ.apply_symm_apply x), id_act]
  comp_act x y z := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc,
      ← eqToHom_eComp (φ.apply_symm_apply x) (φ.apply_symm_apply y) (φ.apply_symm_apply z),
      MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_act, tensorHom_def]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_inv_naturality_middle_assoc]

variable {φ} {obj : Y → V} {act : ∀ y z, obj y ⊗ (φ y ⟶[V] φ z) ⟶ obj z}
  {id_act : ∀ y, obj y ◁ eId V (φ y) ≫ act y y = (ρ_ (obj y)).hom}
  {comp_act : ∀ x y z, obj x ◁ eComp V (φ x) (φ y) (φ z) ≫ act x z =
    (α_ _ _ _).inv ≫ act x y ▷ (φ y ⟶[V] φ z) ≫ act y z}

/-- The value at a labelled object. -/
def ofLabelsObjIso (y : Y) : (ofLabels φ obj act id_act comp_act).obj (φ y) ≅ obj y :=
  eqToIso (congrArg obj (φ.symm_apply_apply y))

/-- The action between labelled objects. -/
theorem ofLabels_act (y z : Y) :
    (ofLabels φ obj act id_act comp_act).act (φ y) (φ z) ≫ (ofLabelsObjIso z).hom =
      (ofLabelsObjIso y).hom ▷ (φ y ⟶[V] φ z) ≫ act y z := by
  have h {y' z' : Y} (hy : y' = y) (hz : z' = z) :
      (obj y' ◁ eqToHom (by rw [hy, hz]) ≫ act y' z') ≫ eqToHom (congrArg obj hz) =
        eqToHom (congrArg obj hy) ▷ (φ y ⟶[V] φ z) ≫ act y z := by
    subst hy hz
    simp
  exact h (φ.symm_apply_apply y) (φ.symm_apply_apply z)

/-- Isomorphisms of actions can be given on the labels. -/
def Iso.ofLabels (φ : Y ≃ C) {G G' : CovariantHomAction V C} (e : ∀ y, G.obj (φ y) ≅ G'.obj (φ y))
    (he : ∀ y z, G.act (φ y) (φ z) ≫ (e z).hom =
      (e y).hom ▷ (φ y ⟶[V] φ z) ≫ G'.act (φ y) (φ z)) : Iso G G' where
  app x := eqToIso (congrArg G.obj (φ.apply_symm_apply x).symm) ≪≫ e (φ.symm x) ≪≫
    eqToIso (congrArg G'.obj (φ.apply_symm_apply x))
  naturality x y := by
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    have h {x' y' : Y} (hx : x' = x) (hy : y' = y) :
        G.act (φ x) (φ y) ≫ eqToHom (by rw [hy]) ≫ (e y').hom ≫ eqToHom (by rw [hy]) =
          (eqToHom (by rw [hx]) ≫ (e x').hom ≫ eqToHom (by rw [hx])) ▷ (φ x ⟶[V] φ y) ≫
            G'.act (φ x) (φ y) := by
      subst hx hy
      simpa using he x' y'
    exact h (φ.symm_apply_apply x) (φ.symm_apply_apply y)

/-- The isomorphism given on the labels has the given values. -/
theorem Iso.ofLabels_app (φ : Y ≃ C) {G G' : CovariantHomAction V C}
    (e : ∀ y, G.obj (φ y) ≅ G'.obj (φ y))
    (he : ∀ y z, G.act (φ y) (φ z) ≫ (e z).hom =
      (e y).hom ▷ (φ y ⟶[V] φ z) ≫ G'.act (φ y) (φ z)) (y : Y) :
    (Iso.ofLabels φ e he).app (φ y) = e y := by
  have h {y' : Y} (hy : y' = y) :
      eqToIso (congrArg (fun z ↦ G.obj (φ z)) hy.symm) ≪≫ e y' ≪≫
        eqToIso (congrArg (fun z ↦ G'.obj (φ z)) hy) = e y := by
    subst hy
    simp
  exact h (φ.symm_apply_apply y)

end Labels

end CovariantHomAction

/-- The enriched functor of an action is corepresented by the same pairs. -/
theorem isEnrichedCorepresentedBy_symm_iff {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] {C : Type w} [EnrichedCategory V C] (G : CovariantHomAction V C) {c : C}
    (η : 𝟙_ V ⟶ G.obj c) :
    IsEnrichedCorepresentedBy (covariantHomActionEquiv.symm G) c η ↔ G.IsCorepresentedBy η := by
  refine forall_congr' fun x ↦ ?_
  change IsIso ((λ_ (c ⟶[V] x)).inv ≫ η ▷ (c ⟶[V] x) ≫ uncurry (curry (G.act c x))) ↔ _
  rw [uncurry_curry]
  rfl

end HigherToposTheory
