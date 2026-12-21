module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
public import Mathlib.CategoryTheory.Presentable.StrongGenerator

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel

universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

def objects : EnrichedCat.{w, u, w} V ⥤ Type w where
  obj C := C
  map F := ↾F.obj

private theorem map_eq_of_eq {C D : EnrichedCat.{w, u, w} V} {F G : C ⟶ D}
    (h : F = G) (x y : C) :
    F.map x y ≫ eqToHom (congrArg₂ (fun a b : D ↦ a ⟶[V] b)
      (congrArg (fun H : C ⟶ D ↦ H.obj x) h) (congrArg (fun H : C ⟶ D ↦ H.obj y) h)) =
      G.map x y := by
  subst G
  simp

def homTransport {C : EnrichedCat.{w, u, w} V} {a a' b b' : C}
    (ha : a = a') (hb : b = b') : (a ⟶[V] b) ⟶ (a' ⟶[V] b') :=
  eqToHom (congrArg₂ (fun x y : C ↦ x ⟶[V] y) ha hb)

@[simp] private theorem homTransport_refl {C : EnrichedCat.{w, u, w} V} (a b : C) :
    homTransport (refl a) (refl b) = 𝟙 (a ⟶[V] b) := rfl

private theorem id_transport {C : EnrichedCat.{w, u, w} V} {a b : C} (h : a = b) :
    eId V a ≫ homTransport h h = eId V b := by
  subst b
  simp

private theorem comp_transport {C : EnrichedCat.{w, u, w} V} {a a' b b' c c' : C}
    (ha : a = a') (hb : b = b') (hc : c = c') :
    eComp V a b c ≫ homTransport ha hc =
      (homTransport ha hb ⊗ₘ homTransport hb hc) ≫ eComp V a' b' c' := by
  subst a' b' c'
  simp

private theorem transport_cancel {C : EnrichedCat.{w, u, w} V} {a a' b b' : C}
    (ha : a = a') (hb : b = b') :
    homTransport ha.symm hb.symm ≫ homTransport ha hb = 𝟙 (a' ⟶[V] b') := by
  subst a' b'
  simp

private theorem map_transport {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D)
    {a a' b b' : C} (ha : a = a') (hb : b = b') :
    homTransport ha hb ≫ F.map a' b' =
      F.map a b ≫ homTransport (congrArg F.obj ha) (congrArg F.obj hb) := by
  subst a' b'
  simp

private theorem point_ext {C : EnrichedCat.{w, u, w} V} {F G : point V ⟶ C}
    (h : F.obj PUnit.unit = G.obj PUnit.unit) : F = G := by
  refine EnrichedFunctor.ext _ (fun ⟨⟩ ↦ h) ?_
  rintro ⟨⟩ ⟨⟩
  have hF := F.map_id PUnit.unit
  have hG := G.map_id PUnit.unit
  change 𝟙 _ ≫ F.map _ _ = _ at hF
  change 𝟙 _ ≫ G.map _ _ = _ at hG
  simp only [Category.id_comp] at hF hG
  rw [hF, hG]
  exact id_transport h

/-- An isomorphism in the ordinary category of enriched categories has a strict inverse.
Conversely, a bijection on objects and isomorphisms on the original homs give that inverse. -/
theorem isIso_of_bijective_of_hom_isIso {C D : EnrichedCat.{w, u, w} V}
    (F : C ⟶ D) (hF : Function.Bijective F.obj) (hmap : ∀ x y, IsIso (F.map x y)) :
    IsIso F := by
  let e : C ≃ D := Equiv.ofBijective F.obj hF
  have he (x : D) : F.obj (e.symm x) = x := e.apply_symm_apply x
  let t (x y : D) := homTransport (he x).symm (he y).symm
  let G : D ⟶ C :=
    { obj := e.symm
      map := fun x y ↦ t x y ≫ inv (F.map (e.symm x) (e.symm y))
      map_id := fun x ↦ by
        apply (cancel_mono (F.map (e.symm x) (e.symm x))).1
        simp [t, id_transport]
      map_comp := fun x y z ↦ by
        apply (cancel_mono (F.map (e.symm x) (e.symm z))).1
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
        rw [F.map_comp, ← tensorHom_comp_tensorHom_assoc]
        slice_rhs 2 3 => rw [tensorHom_comp_tensorHom, IsIso.inv_hom_id, IsIso.inv_hom_id, tensorHom_id]
        simpa only [id_whiskerRight, Category.id_comp] using comp_transport (he x).symm (he y).symm (he z).symm }
  have hGF : G ≫ F = 𝟙 D := by
    refine EnrichedFunctor.ext _ he ?_
    intro x y
    change ((t x y ≫ inv (F.map (e.symm x) (e.symm y))) ≫ F.map (e.symm x) (e.symm y)) ≫
      homTransport (he x) (he y) = 𝟙 _
    calc
      _ = t x y ≫ homTransport (he x) (he y) := by
        simp only [Category.assoc, IsIso.inv_hom_id_assoc]
      _ = _ := transport_cancel _ _
  have hmono : Mono F := ⟨fun {X} A B h ↦ by
    have hobj (x : X) : A.obj x = B.obj x :=
      hF.1 (congrArg (fun H : X ⟶ D ↦ H.obj x) h)
    refine EnrichedFunctor.ext _ hobj ?_
    intro x y
    apply (cancel_mono (F.map (B.obj x) (B.obj y))).1
    have hh := map_eq_of_eq h x y
    change (A.map x y ≫ F.map _ _) ≫ _ = B.map x y ≫ F.map _ _ at hh
    change (A.map x y ≫ homTransport (hobj x) (hobj y)) ≫ F.map _ _ = _
    rw [Category.assoc, map_transport, ← Category.assoc]
    exact hh⟩
  exact ⟨⟨G, (cancel_mono F).1 (by simp [Category.assoc, hGF]), hGF⟩⟩

variable [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- The point and free single-edge categories on a small base generating family. -/
noncomputable def generatorFamily (P : ObjectProperty V) :
    Option (Subtype P) → EnrichedCat.{w, u, w} V
  | none => point V
  | some K => walkingArrow K.val

theorem generatorFamily_isStrongGenerator {P : ObjectProperty V} (hP : P.IsStrongGenerator) :
    (ObjectProperty.ofObj (generatorFamily P)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro C D F G h
    have hobj (x : C) : F.obj x = G.obj x :=
      congrArg (fun H : point V ⟶ D ↦ H.obj PUnit.unit) (h _ ⟨none⟩ (selectObject V x))
    refine EnrichedFunctor.ext _ hobj ?_
    intro x y
    apply hP.isSeparating
    intro K hK f
    let A : walkingArrow K ⟶ C := WalkingArrow.desc K x y f
    have he := h _ ⟨some (⟨K, hK⟩ : Subtype P)⟩ A
    have hh := map_eq_of_eq he Obj.source Obj.target
    change (f ≫ F.map x y) ≫ homTransport (hobj x) (hobj y) = f ≫ G.map x y at hh
    exact (Category.assoc _ _ _).symm.trans hh
  · intro C D F _ h
    have hinj : Function.Injective F.obj := by
      intro x y hxy
      have he : selectObject V x ≫ F = selectObject V y ≫ F := point_ext hxy
      exact congrArg (fun H : point V ⟶ C ↦ H.obj PUnit.unit) ((cancel_mono F).1 he)
    have hsurj : Function.Surjective F.obj := by
      intro y
      obtain ⟨G, e⟩ := h _ ⟨none⟩ (selectObject V y)
      exact ⟨G.obj PUnit.unit, congrArg (fun H : point V ⟶ D ↦ H.obj PUnit.unit) e⟩
    refine isIso_of_bijective_of_hom_isIso F ⟨hinj, hsurj⟩ fun x y ↦ ?_
    have : Mono (F.map x y) := ⟨fun {K} a b he ↦ by
      let A : walkingArrow K ⟶ C := WalkingArrow.desc K x y a
      let B : walkingArrow K ⟶ C := WalkingArrow.desc K x y b
      have hab : A ≫ F = B ≫ F :=
        WalkingArrow.ext K rfl rfl (by
          change (a ≫ F.map x y) ≫ 𝟙 _ = b ≫ F.map x y
          simpa using he)
      have e := map_eq_of_eq ((cancel_mono F).1 hab) Obj.source Obj.target
      change a ≫ 𝟙 _ = b at e
      simpa using e⟩
    apply hP.isIso_of_mono
    intro K hK f
    let G : walkingArrow K ⟶ D := WalkingArrow.desc K (F.obj x) (F.obj y) f
    obtain ⟨H, e⟩ := h _ ⟨some (⟨K, hK⟩ : Subtype P)⟩ G
    have hx : H.obj Obj.source = x :=
      hinj (congrArg (fun A : walkingArrow K ⟶ D ↦ A.obj Obj.source) e)
    have hy : H.obj Obj.target = y :=
      hinj (congrArg (fun A : walkingArrow K ⟶ D ↦ A.obj Obj.target) e)
    refine ⟨H.map Obj.source Obj.target ≫ homTransport hx hy, ?_⟩
    have he := map_eq_of_eq e Obj.source Obj.target
    change (H.map Obj.source Obj.target ≫ F.map _ _) ≫
      homTransport (congrArg F.obj hx) (congrArg F.obj hy) = f at he
    change (H.map Obj.source Obj.target ≫ homTransport hx hy) ≫ F.map x y = f
    rw [Category.assoc, map_transport, ← Category.assoc]
    exact he

end HigherToposTheory.EnrichedModel
