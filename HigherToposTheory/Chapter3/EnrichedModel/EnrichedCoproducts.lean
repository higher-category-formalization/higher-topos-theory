module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGeneratorSizes
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HomotopicalAlgebra MorphismProperty
open HigherToposTheory.EnrichedModel.FilteredEnrichedColimits (mapHom mapHom_comp mapHom_rfl)
open scoped Classical

namespace HigherToposTheory.EnrichedModel.EnrichedCoproducts

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)]
  {I : Type w} (C : I → EnrichedCat.{w,u,w} V)

abbrev Obj := Σ i, C i

def hom : Obj C → Obj C → V
  | ⟨i, a⟩, ⟨j, b⟩ =>
    if h : i = j then a ⟶[V] (h.symm ▸ b : C i) else ⊥_ V

omit [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)] in
theorem hom_same (i : I) (a b : C i) : hom C ⟨i, a⟩ ⟨i, b⟩ = (a ⟶[V] b) := by
  simp [hom]

def homInitial {i j : I} (a : C i) (b : C j) (h : i ≠ j) :
    IsInitial (hom C ⟨i, a⟩ ⟨j, b⟩) := by
  simpa [hom, h] using (initialIsInitial : IsInitial (⊥_ V))

def ident (x : Obj C) : 𝟙_ V ⟶ hom C x x :=
  eId V x.2 ≫ eqToHom (hom_same C x.1 x.2 x.2).symm

def compose : ∀ (x y z : Obj C), (hom C x y ⊗ hom C y z) ⟶ hom C x z
  | ⟨i, a⟩, ⟨j, b⟩, ⟨k, c⟩ => by
    by_cases h : i = j
    · subst j
      by_cases h' : i = k
      · subst k
        exact (eqToHom (hom_same C i a b) ⊗ₘ eqToHom (hom_same C i b c)) ≫
          eComp V a b c ≫ eqToHom (hom_same C i a c).symm
      · exact ((homInitial C b c h').isInitialObj (tensorLeft _) _).to _
    · exact ((homInitial C a b h).isInitialObj (tensorRight _) _).to _

@[simp] theorem compose_same (i : I) (a b c : C i) :
    compose C ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩ =
      (eqToHom (hom_same C i a b) ⊗ₘ eqToHom (hom_same C i b c)) ≫ eComp V a b c ≫
        eqToHom (hom_same C i a c).symm := by
  simp [compose]

omit [HasInitial V] [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)] in
private theorem transport_id_comp {D : EnrichedCat.{w,u,w} V} (a b : D) {A B : V}
    (hA : A = (a ⟶[V] a)) (hB : B = (a ⟶[V] b)) :
    (λ_ B).inv ≫ (eId V a ≫ eqToHom hA.symm) ▷ B ≫
      ((eqToHom hA ⊗ₘ eqToHom hB) ≫ eComp V a a b ≫ eqToHom hB.symm) = 𝟙 B := by
  subst A B
  simp

omit [HasInitial V] [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)] in
private theorem transport_comp_id {D : EnrichedCat.{w,u,w} V} (a b : D) {A B : V}
    (hA : A = (a ⟶[V] b)) (hB : B = (b ⟶[V] b)) :
    (ρ_ A).inv ≫ A ◁ (eId V b ≫ eqToHom hB.symm) ≫
      ((eqToHom hA ⊗ₘ eqToHom hB) ≫ eComp V a b b ≫ eqToHom hA.symm) = 𝟙 A := by
  subst A B
  simp

omit [HasInitial V] [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)] in
private theorem transport_assoc {D : EnrichedCat.{w,u,w} V} (a b c d : D)
    {AB BC CD AC BD AD : V} (hab : AB = (a ⟶[V] b)) (hbc : BC = (b ⟶[V] c))
    (hcd : CD = (c ⟶[V] d)) (hac : AC = (a ⟶[V] c)) (hbd : BD = (b ⟶[V] d))
    (had : AD = (a ⟶[V] d)) :
    (α_ AB BC CD).inv ≫
      ((eqToHom hab ⊗ₘ eqToHom hbc) ≫ eComp V a b c ≫ eqToHom hac.symm) ▷ CD ≫
      ((eqToHom hac ⊗ₘ eqToHom hcd) ≫ eComp V a c d ≫ eqToHom had.symm) =
    AB ◁ ((eqToHom hbc ⊗ₘ eqToHom hcd) ≫ eComp V b c d ≫ eqToHom hbd.symm) ≫
      ((eqToHom hab ⊗ₘ eqToHom hbd) ≫ eComp V a b d ≫ eqToHom had.symm) := by
  subst AB BC CD AC BD AD
  simp

set_option backward.isDefEq.respectTransparency false in
@[instance_reducible] def enrichment : EnrichedCategory V (Obj C) where
  Hom := hom C
  id := ident C
  comp := compose C
  id_comp := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst j
      rw [compose_same]
      exact transport_id_comp a b (hom_same C i a a) (hom_same C i a b)
    · exact (homInitial C a b h).hom_ext _ _
  comp_id := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    by_cases h : i = j
    · subst j
      rw [compose_same]
      exact transport_comp_id a b (hom_same C i a b) (hom_same C i b b)
    · exact (homInitial C a b h).hom_ext _ _
  assoc := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ⟨l, d⟩
    by_cases h : i = j
    · subst j
      by_cases h' : i = k
      · subst k
        by_cases h'' : i = l
        · subst l
          simp only [compose_same]
          exact transport_assoc a b c d (hom_same C i a b) (hom_same C i b c) (hom_same C i c d)
            (hom_same C i a c) (hom_same C i b d) (hom_same C i a d)
        · exact (((homInitial C c d h'').isInitialObj (tensorLeft _) _).isInitialObj
            (tensorLeft _) _).hom_ext _ _
      · exact (((homInitial C b c h').isInitialObj (tensorRight _) _).isInitialObj
          (tensorLeft _) _).hom_ext _ _
    · exact ((homInitial C a b h).isInitialObj (tensorRight _) _).hom_ext _ _

def obj : EnrichedCat.{w,u,w} V := @EnrichedCat.of V _ _ (Obj C) (enrichment C)

set_option backward.isDefEq.respectTransparency false in
def ι (i : I) : C i ⟶ obj C where
  obj a := ⟨i, a⟩
  map a b := eqToHom (hom_same C i a b).symm
  map_id a := rfl
  map_comp a b c := by
    change _ = (_ ⊗ₘ _) ≫ compose C _ _ _
    rw [compose_same, tensorHom_comp_tensorHom_assoc, eqToHom_trans, eqToHom_trans,
      eqToHom_refl, eqToHom_refl]
    simp

variable {D : EnrichedCat.{w,u,w} V}

def descMap (f : ∀ i, C i ⟶ D) (x y : Obj C) :
    hom C x y ⟶ ((f x.1).obj x.2 ⟶[V] (f y.1).obj y.2) := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  by_cases h : i = j
  · subst j
    exact eqToHom (hom_same C i a b) ≫ (f i).map a b
  · exact (homInitial C a b h).to _

omit [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)] in
@[simp] theorem descMap_same (f : ∀ i, C i ⟶ D) (i : I) (a b : C i) :
    descMap C f ⟨i, a⟩ ⟨i, b⟩ = eqToHom (hom_same C i a b) ≫ (f i).map a b := by
  simp [descMap]

set_option backward.isDefEq.respectTransparency false in
def desc (f : ∀ i, C i ⟶ D) : obj C ⟶ D where
  obj x := (f x.1).obj x.2
  map := descMap C f
  map_id := by
    rintro ⟨i, a⟩
    change ident C ⟨i, a⟩ ≫ descMap C f ⟨i, a⟩ ⟨i, a⟩ = _
    simp [ident]
  map_comp := by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩
    change compose C ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ ≫ descMap C f ⟨i, a⟩ ⟨k, c⟩ = _
    by_cases h : i = j
    · subst j
      by_cases h' : i = k
      · subst k
        change _ = (descMap C f ⟨i, a⟩ ⟨i, b⟩ ⊗ₘ descMap C f ⟨i, b⟩ ⟨i, c⟩) ≫ _
        simp only [compose_same, descMap_same, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, ← tensorHom_comp_tensorHom_assoc, EnrichedFunctor.map_comp]
      · exact ((homInitial C b c h').isInitialObj (tensorLeft _) _).hom_ext _ _
    · exact ((homInitial C a b h).isInitialObj (tensorRight _) _).hom_ext _ _

theorem ι_desc (f : ∀ i, C i ⟶ D) (i : I) : ι C i ≫ desc C f = f i := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) ?_
  intro a b
  change (eqToHom (hom_same C i a b).symm ≫ descMap C f ⟨i,a⟩ ⟨i,b⟩) ≫ 𝟙 _ = _
  simp

theorem hom_ext {f g : obj C ⟶ D} (h : ∀ i, ι C i ≫ f = ι C i ≫ g) : f = g := by
  let eqObj (x : obj C) : f.obj x = g.obj x :=
    congrArg (fun H : C x.1 ⟶ D ↦ H.obj x.2) (h x.1)
  refine EnrichedFunctor.ext V eqObj ?_
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i = j
  · subst j
    apply (cancel_epi (eqToHom (hom_same C i a b).symm)).1
    have h₁ := mapHom_comp (h i) (a := a) (b := b) rfl rfl (eqObj ⟨i,a⟩) (eqObj ⟨i,b⟩) rfl rfl
    have h₂ := mapHom_comp (rfl : ι C i ≫ g = _) (a := a) (b := b) rfl rfl rfl rfl rfl rfl
    change (ι C i).map a b ≫ mapHom f (eqObj ⟨i,a⟩) (eqObj ⟨i,b⟩) =
      (ι C i).map a b ≫ g.map ((ι C i).obj a) ((ι C i).obj b)
    simpa only [mapHom_rfl] using h₁.trans h₂.symm
  · exact (homInitial C a b e).hom_ext _ _

def cofanIsColimit : IsColimit (Cofan.mk (obj C) (ι C)) :=
  Cofan.IsColimit.mk _ (fun s ↦ desc C s.inj) (fun s ↦ ι_desc C s.inj)
    (fun s _ fac ↦ hom_ext C fun i ↦ (fac i).trans (ι_desc C s.inj i).symm)

theorem hasCoproducts : HasCoproducts.{w} (EnrichedCat.{w,u,w} V) :=
  hasCoproducts_of_colimit_cofans (fun f ↦ Cofan.mk (obj f) (ι f)) (fun f ↦ cofanIsColimit f)

/-- After constructing arbitrary small coproducts, ordinary coequalizers are
the remaining colimits required by the strong-generator criterion. -/
theorem isLocallyPresentable_iff_hasCoequalizers [HasColimitsOfSize.{w,w} V]
    [IsLocallyPresentable.{w} V]
    [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorLeft v)]
    [∀ v : V, PreservesColimitsOfSize.{w,w} (tensorRight v)] :
    IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) ↔ HasCoequalizers (EnrichedCat.{w,u,w} V) := by
  have := hasCoproducts (V := V)
  rw [isLocallyPresentable_enriched_iff_hasColimits]
  refine ⟨fun _ ↦ inferInstance, fun _ ↦ has_colimits_of_hasCoequalizers_and_coproducts⟩

end

end HigherToposTheory.EnrichedModel.EnrichedCoproducts
