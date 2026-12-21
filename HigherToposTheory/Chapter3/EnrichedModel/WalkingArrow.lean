module

public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HigherToposTheory.EnrichedModel.WalkingArrow

universe o v u

inductive Obj {V : Type u} (K : V) : Type o where
  | source
  | target

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

open Obj

noncomputable def hom (K : V) : Obj.{o} K → Obj.{o} K → V
  | source, source => 𝟙_ V
  | source, target => K
  | target, source => ⊥_ V
  | target, target => 𝟙_ V

noncomputable def initialTensor (X : V) : IsInitial ((⊥_ V) ⊗ X) :=
  initialIsInitial.isInitialObj (tensorRight X) _

noncomputable def tensorInitial (X : V) : IsInitial (X ⊗ (⊥_ V)) :=
  initialIsInitial.isInitialObj (tensorLeft X) _

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
def ident (K : V) : ∀ a : Obj.{o} K, 𝟙_ V ⟶ hom K a a
  | source => 𝟙 _
  | target => 𝟙 _

noncomputable def comp (K : V) :
    ∀ a b c : Obj.{o} K, (hom K a b ⊗ hom K b c) ⟶ hom K a c
  | source, source, source => (λ_ _).hom
  | source, source, target => (λ_ _).hom
  | source, target, source => (tensorInitial K).to _
  | source, target, target => (ρ_ _).hom
  | target, source, source => (ρ_ _).hom
  | target, source, target => (initialTensor K).to _
  | target, target, source => (λ_ _).hom
  | target, target, target => (λ_ _).hom

noncomputable instance enrichment (K : V) : EnrichedCategory V (Obj.{o} K) where
  Hom := hom K
  id := ident K
  comp := comp K
  id_comp := by
    rintro (_ | _) (_ | _) <;> simp [ident, hom, comp]
  comp_id := by
    rintro (_ | _) (_ | _) <;> simp [ident, hom, comp, unitors_equal]
  assoc := by
    rintro (_ | _) (_ | _) (_ | _) (_ | _)
    all_goals
      simp only [hom, comp]
    all_goals first
      | apply (initialTensor _).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (initialTensor _)).hom_ext
      | apply (IsInitial.isInitialObj (tensorLeft _) _ (tensorInitial _)).hom_ext
      | monoidal

section Classification

variable {C : Type*} [EnrichedCategory V C]

omit [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem leftIdentity {K : V} (x y : C) (f : K ⟶ (x ⟶[V] y)) :
    (λ_ K).hom ≫ f = (eId V x ⊗ₘ f) ≫ eComp V x x y := by
  rw [tensorHom_def', ← leftUnitor_naturality]
  rw [← cancel_epi (λ_ K).inv]
  simp

omit [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem rightIdentity {K : V} (x y : C) (f : K ⟶ (x ⟶[V] y)) :
    (ρ_ K).hom ≫ f = (f ⊗ₘ eId V y) ≫ eComp V x y y := by
  rw [tensorHom_def, ← rightUnitor_naturality, ← cancel_epi (ρ_ K).inv]
  simp

omit [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
private theorem transportId {a b : C} (h : a = b) :
    eId V a ≫ eqToHom (by rw [h]) = eId V b := by
  subst b
  exact Category.comp_id _

/-- A specified map on the forward hom and two specified objects define a functor. -/
noncomputable def desc (K : V) (x y : C) (f : K ⟶ (x ⟶[V] y)) :
    EnrichedFunctor V (Obj.{o} K) C where
  obj
    | source => x
    | target => y
  map
    | source, source => eId V x
    | source, target => f
    | target, source => initial.to _
    | target, target => eId V y
  map_id := by
    rintro (_ | _) <;> exact Category.id_comp _
  map_comp := by
    rintro (_ | _) (_ | _) (_ | _)
    all_goals first
      | exact (tensorInitial _).hom_ext _ _
      | exact (initialTensor _).hom_ext _ _
      | exact leftIdentity _ _ _
      | exact rightIdentity _ _ _

theorem ext (K : V) {F G : EnrichedFunctor V (Obj.{o} K) C}
    (hs : F.obj source = G.obj source) (ht : F.obj target = G.obj target)
    (hf : F.map source target ≫ eqToHom (by rw [hs, ht]) = G.map source target) :
    F = G := by
  refine EnrichedFunctor.ext _ (fun a ↦ match a with | source => hs | target => ht) ?_
  rintro (_ | _) (_ | _)
  · have hF := F.map_id source
    have hG := G.map_id source
    change 𝟙 _ ≫ F.map source source = _ at hF
    change 𝟙 _ ≫ G.map source source = _ at hG
    simp only [Category.id_comp] at hF hG
    rw [hF, hG]
    exact transportId hs
  · exact hf
  · exact initialIsInitial.hom_ext _ _
  · have hF := F.map_id target
    have hG := G.map_id target
    change 𝟙 _ ≫ F.map target target = _ at hF
    change 𝟙 _ ≫ G.map target target = _ at hG
    simp only [Category.id_comp] at hF hG
    rw [hF, hG]
    exact transportId ht

end Classification

end HigherToposTheory.EnrichedModel.WalkingArrow
