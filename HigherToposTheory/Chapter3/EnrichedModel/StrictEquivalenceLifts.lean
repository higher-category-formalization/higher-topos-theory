module

public import HigherToposTheory.Chapter3.EnrichedModel.LocalFibrations
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedMonoidalLocalization
import HigherToposTheory.Chapter1.ModelCategoryHomotopyExtension
import Mathlib.AlgebraicTopology.ModelCategory.Opposite
import Mathlib.CategoryTheory.Localization.Opposite

/-!
# Strict lifting of enriched equivalences

[HTT Remark A.3.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
April 2017, printed pp. 861–862. Let `F : C → C'` be an enriched functor whose maps of
mapping objects are fibrations, with `C'` locally fibrant and a cofibrant unit. Every
isomorphism of the homotopy category of `C'` is represented by an equivalence, and with
a fixed source object over the target, the class of an equivalence lifts to an
isomorphism exactly when the equivalence lifts strictly to an equivalence. Hence
condition (ii) of Definition A.3.2.9 is equivalent to condition (ii').

The homotopy category is formed with any lax monoidal localization at the weak
equivalences whose unit comparison is invertible. This covers the strong monoidal
localization of the opening of §A.3.2 when it exists, and in general the derived
right-lax localization `DerivedMonoidalLocalization.homotopyBase`, which is the correction
of that opening tracked in
[Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356).
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra Opposite
open CategoryTheory.Functor.LaxMonoidal

namespace HigherToposTheory.EnrichedModel

universe w u w' u' o p

/-- The dual of HTT Proposition A.2.3.1. A lift from a cofibrant object along
a fibration over a fibrant object can be made strict while representing the
prescribed morphism in the localization at weak equivalences. -/
private theorem exists_strict_lift_of_localization
    {V : Type*} [Category* V] [ModelCategory V] {H : Type*} [Category* H]
    (L : V ⥤ H) [L.IsLocalization (weakEquivalences V)]
    {U A B : V} [IsCofibrant U] [IsFibrant B]
    (p : A ⟶ B) [Fibration p] (f : U ⟶ B) (β : L.obj U ⟶ L.obj A)
    (hβ : β ≫ L.map p = L.map f) :
    ∃ g : U ⟶ A, g ≫ p = f ∧ L.map g = β := by
  let : L.op.IsLocalization (weakEquivalences Vᵒᵖ) := by
    rw [weakEquivalences_op]
    infer_instance
  let : IsCofibrant (op B) :=
    (isCofibrant_iff_of_isInitial (terminal.from B).op terminalIsTerminal.op).2
      inferInstance
  let : IsCofibrant (op A) := isCofibrant_of_cofibration p.op
  let : IsFibrant (op U) :=
    (isFibrant_iff_of_isTerminal (initial.to U).op initialIsInitial.op).2
      inferInstance
  have hβop : L.op.map p.op ≫ β.op = L.op.map f.op :=
    congrArg Quiver.Hom.op hβ
  obtain ⟨g, hg, hLg⟩ :=
    exists_strict_extension_of_localization L.op p.op f.op β.op hβop
  exact ⟨g.unop, congrArg Quiver.Hom.unop hg, congrArg Quiver.Hom.unop hLg⟩

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {C : Type o} {D : Type p} [EnrichedCategory V C] [EnrichedCategory V D]

/-- The map of mapping objects with a specified target endpoint. -/
def mapHomToEndpoint (F : EnrichedFunctor V C D) {x y : C} {z : D}
    (h : F.obj y = z) : (x ⟶[V] y) ⟶ (F.obj x ⟶[V] z) :=
  F.map x y ≫ eqToHom (congrArg (fun t ↦ F.obj x ⟶[V] t) h)

@[simp]
theorem mapHomToEndpoint_rfl (F : EnrichedFunctor V C D) (x y : C) :
    mapHomToEndpoint F (x := x) (y := y) rfl = F.map x y :=
  Category.comp_id _

section Lifting

variable {H : Type u'} [Category.{w'} H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]

/-- HTT Remark A.3.2.10, condition (ii'): every equivalence `F(X) → Y` of the target lifts
to an equivalence `X → Y'` of the source with `F(Y') = Y`, through the map of mapping
objects. -/
def HasEquivalenceLifts (F : EnrichedFunctor V C D) : Prop :=
  ∀ (x : C) (y : D) (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)), IsEnrichedEquivalence L f →
    ∃ (y' : C) (h : F.obj y' = y) (g : 𝟙_ V ⟶ (x ⟶[V] y')),
      IsEnrichedEquivalence L g ∧ g ≫ mapHomToEndpoint F h = f

private theorem homTo_injective {E : Type*} [EnrichedCategory V E] {x y : E} :
    Function.Injective (ForgetEnrichment.homTo H (C := TransportEnrichment L E)
      (X := ForgetEnrichment.of H (C := TransportEnrichment L E) x)
      (Y := ForgetEnrichment.of H (C := TransportEnrichment L E) y)) :=
  fun _ _ h ↦ h

private theorem homTo_homotopyArrow {E : Type*} [EnrichedCategory V E] {x y : E}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    ForgetEnrichment.homTo H (homotopyArrow L f) = ε L ≫ L.map f := rfl

private theorem homTo_compatibility (F : EnrichedFunctor V C D) {x y : C} {z : D}
    (h : F.obj y = z) (a : homotopyObject L x ⟶ homotopyObject L y) :
    ForgetEnrichment.homTo H ((homotopyFunctor L F).map a ≫
      eqToHom (congrArg (fun t : D ↦ homotopyObject L t) h)) =
      ForgetEnrichment.homTo H a ≫ L.map (mapHomToEndpoint F h) := by
  subst z
  change ForgetEnrichment.homTo H ((homotopyFunctor L F).map a ≫ 𝟙 _) = _
  rw [Category.comp_id, mapHomToEndpoint_rfl]
  rfl

variable [ModelCategory V] [L.IsLocalization (weakEquivalences V)] [IsIso (ε L)]
  [IsCofibrant (𝟙_ V)]

/-- HTT Remark A.3.2.10: if the mapping object is fibrant, every isomorphism of the
homotopy category is the class of an equivalence. -/
theorem represents_homotopyIso {x y : C} [IsFibrant (x ⟶[V] y)]
    (e : homotopyObject L x ≅ homotopyObject L y) :
    ∃ f : 𝟙_ V ⟶ (x ⟶[V] y), IsEnrichedEquivalence L f ∧ homotopyArrow L f = e.hom := by
  obtain ⟨f, hf⟩ := map_surjective_of_isLocalization L (𝟙_ V) (x ⟶[V] y)
    (inv (ε L) ≫ ForgetEnrichment.homTo H e.hom)
  have he : homotopyArrow L f = e.hom := homTo_injective L (by
    rw [homTo_homotopyArrow, hf, IsIso.hom_inv_id_assoc])
  refine ⟨f, ?_, he⟩
  change IsIso (homotopyArrow L f)
  rw [he]
  infer_instance

/-- HTT Remark A.3.2.10: with a fixed source object over the target object, the class of
an arrow lifts to an isomorphism of the homotopy category exactly when the arrow lifts
strictly to an equivalence. -/
theorem lifts_homotopyIso_iff (F : EnrichedFunctor V C D) (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant V D) {x y' : C} {y : D} (h : F.obj y' = y)
    (f : 𝟙_ V ⟶ (F.obj x ⟶[V] y)) :
    (∃ e : homotopyObject L x ≅ homotopyObject L y',
      (homotopyFunctor L F).map e.hom ≫
        eqToHom (congrArg (fun t : D ↦ homotopyObject L t) h) = homotopyArrow L f) ↔
    ∃ g : 𝟙_ V ⟶ (x ⟶[V] y'), IsEnrichedEquivalence L g ∧ g ≫ mapHomToEndpoint F h = f := by
  constructor
  · rintro ⟨e, he⟩
    let p : (x ⟶[V] y') ⟶ (F.obj x ⟶[V] y) := mapHomToEndpoint F h
    let : Fibration p := by
      subst y
      dsimp only [p]
      rw [mapHomToEndpoint_rfl]
      exact hF x y'
    let := hD (F.obj x) y
    have hq : (inv (ε L) ≫ ForgetEnrichment.homTo H e.hom) ≫ L.map p = L.map f := by
      have h1 := homTo_compatibility L F h e.hom
      rw [he] at h1
      rw [Category.assoc, ← h1]
      exact IsIso.inv_hom_id_assoc (ε L) (L.map f)
    obtain ⟨g, hg, hQ⟩ := exists_strict_lift_of_localization L p f _ hq
    have hge : homotopyArrow L g = e.hom := homTo_injective L (by
      rw [homTo_homotopyArrow, hQ, IsIso.hom_inv_id_assoc])
    refine ⟨g, ?_, hg⟩
    change IsIso (homotopyArrow L g)
    rw [hge]
    infer_instance
  · rintro ⟨g, hg, hgf⟩
    let : IsIso (homotopyArrow L g) := hg
    refine ⟨asIso (homotopyArrow L g), homTo_injective L (E := D) ?_⟩
    rw [asIso_hom, homTo_compatibility L F h, homTo_homotopyArrow, Category.assoc,
      ← L.map_comp, hgf]
    rfl

/-- HTT Remark A.3.2.10. For a functor satisfying condition (i) of Definition A.3.2.9 with
a locally fibrant target, the quasi-fibration condition (ii) on homotopy categories is
equivalent to the strict equivalence-lifting condition (ii'). -/
theorem isIsofibration_homotopyFunctor_iff_hasEquivalenceLifts (F : EnrichedFunctor V C D)
    (hF : HasHomFibrations F) (hD : IsLocallyFibrant V D) :
    OrdinaryCat.IsIsofibration (homotopyFunctor L F) ↔ HasEquivalenceLifts L F := by
  constructor
  · intro hl x y f hf
    let ef : (homotopyFunctor L F).obj (homotopyObject L x) ≅ homotopyObject L y :=
      @asIso _ _ _ _ (homotopyArrow (C := D) L f) hf
    obtain ⟨z, hz, e, he⟩ := hl (homotopyObject L x) (homotopyObject L y) ef
    let y' : C := z
    have h : F.obj y' = y := hz
    obtain ⟨g, hg, hgf⟩ := (lifts_homotopyIso_iff L F hF hD h f).1 ⟨e, he⟩
    exact ⟨y', h, g, hg, hgf⟩
  · intro hl X Y e
    let x : C := X
    let y : D := Y
    let := hD (F.obj x) y
    obtain ⟨f, hf, he⟩ := represents_homotopyIso L (x := F.obj x) (y := y) e
    obtain ⟨y', h, g, hg, hgf⟩ := hl x y f hf
    obtain ⟨i, hi⟩ := (lifts_homotopyIso_iff L F hF hD h f).2 ⟨g, hg, hgf⟩
    exact ⟨homotopyObject L y', congrArg (fun t : D ↦ homotopyObject L t) h, i, hi.trans he⟩

/-- HTT Remark A.3.2.10: over a locally fibrant target, local fibrations are the functors
satisfying conditions (i) and (ii'). -/
theorem isLocalFibration_iff_hasEquivalenceLifts (F : EnrichedFunctor V C D)
    (hD : IsLocallyFibrant V D) :
    IsLocalFibration L F ↔ HasHomFibrations F ∧ HasEquivalenceLifts L F :=
  ⟨fun h ↦ ⟨h.1, (isIsofibration_homotopyFunctor_iff_hasEquivalenceLifts L F h.1 hD).1 h.2⟩,
    fun h ↦ ⟨h.1, (isIsofibration_homotopyFunctor_iff_hasEquivalenceLifts L F h.1 hD).2 h.2⟩⟩

end Lifting

section Derived

variable [ModelCategory V] [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

/-- HTT Remark A.3.2.10 for the derived right-lax homotopy category of an arbitrary monoidal
model category with cofibrant unit (the correction of Hub #3356). -/
theorem isLocalFibration_derived_iff (F : EnrichedFunctor V C D) (hD : IsLocallyFibrant V D) :
    IsLocalFibration (DerivedMonoidalLocalization.homotopyBase V) F ↔
      HasHomFibrations F ∧ HasEquivalenceLifts (DerivedMonoidalLocalization.homotopyBase V) F :=
  isLocalFibration_iff_hasEquivalenceLifts _ F hD

/-- HTT Definition A.3.2.1 for the derived right-lax homotopy category of an arbitrary
monoidal model category with cofibrant unit (the correction of Hub #3356): the induced
functor of homotopy enrichments is an equivalence of enriched categories exactly when
(1) every map of mapping objects is a weak equivalence and (2) every object of `hC'` is
isomorphic to the image of an object of `C`. -/
theorem derivedEnrichedEquivalence_iff (F : EnrichedFunctor V C D) :
    LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (LeanFormalizations.Quasicategories.enrichedFunctorTransport
          (DerivedMonoidalLocalization.homotopyBase V) F) ↔
      (∀ x y, WeakEquivalence (F.map x y)) ∧
        (homotopyFunctor (DerivedMonoidalLocalization.homotopyBase V) F).EssSurj :=
  localizedEnrichedEquivalence_iff _ F

end Derived

section AllCofibrant

/-! ### Comparison with the strong monoidal localization

When every object is cofibrant, the weak equivalences are stable under tensoring and the
strong monoidal localization `homotopyBase V` of the opening of §A.3.2 exists. Its homotopy
category of an enriched category is identified with the derived one, identically on objects
and morphisms. Hence the notions of Definition A.3.2.9 formed with either localization
agree. -/

variable [ModelCategory V] [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

set_option backward.isDefEq.respectTransparency false

local notation "Lw" => MorphismProperty.Q (weakEquivalences V)
local notation "Qm" => DerivedMonoidalLocalization.homotopyBase V
local notation "Hd" => DerivedMonoidalLocalization.Target Lw
local notation "Qs" => homotopyBase V
local notation "S" => LocalizedMonoidal Lw (weakEquivalences V) (Iso.refl _)
local notation "K" => MorphismProperty.Localization (weakEquivalences V)

private noncomputable abbrev derivedTensor : K × K ⥤ K := tensor Hd
private noncomputable abbrev strongTensor : K × K ⥤ K := tensor S

-- Each tensor comparison is a natural isomorphism after precomposition
-- with the product localization, since every factor is cofibrant here.
@[instance_reducible] private noncomputable def derivedTensorLift
    (allCofibrant : ∀ X : V, IsCofibrant X) :
    Localization.Lifting ((Lw).prod Lw) ((weakEquivalences V).prod (weakEquivalences V))
      (tensor V ⋙ Lw) (derivedTensor (V := V)) where
  iso := NatIso.ofComponents
    (fun X : V × V ↦ by
      letI : IsCofibrant X.1 := allCofibrant X.1
      letI : IsCofibrant X.2 := allCofibrant X.2
      exact @asIso _ _ _ _ (DerivedMonoidalLocalization.tensorator Lw X.1 X.2)
        (DerivedMonoidalLocalization.tensorator_isIso Lw X.1 X.2))
    (fun {X Y} f ↦ by
      change ((Qm).map f.1 ⊗ₘ (Qm).map f.2) ≫ μ Qm Y.1 Y.2 =
        μ Qm X.1 X.2 ≫ (Qm).map (f.1 ⊗ₘ f.2)
      exact μ_natural Qm f.1 f.2)

@[instance_reducible] private noncomputable def strongTensorLift :
    Localization.Lifting ((Lw).prod Lw) ((weakEquivalences V).prod (weakEquivalences V))
      (tensor V ⋙ Lw) (strongTensor (V := V)) where
  iso := NatIso.ofComponents (fun X ↦ Functor.Monoidal.μIso Qs X.1 X.2)
    (fun f ↦ μ_natural Qs f.1 f.2)

private noncomputable def tensorComparison (allCofibrant : ∀ X : V, IsCofibrant X) :
    derivedTensor (V := V) ⟶ strongTensor (V := V) :=
  letI := derivedTensorLift allCofibrant
  letI := strongTensorLift (V := V)
  Localization.liftNatTrans ((Lw).prod Lw) ((weakEquivalences V).prod (weakEquivalences V))
    (tensor V ⋙ Lw) (tensor V ⋙ Lw) (derivedTensor (V := V)) (strongTensor (V := V)) (𝟙 _)

omit [IsCofibrant (𝟙_ V)] in
private theorem tensorComparison_app (allCofibrant : ∀ X : V, IsCofibrant X) (X Y : V) :
    (tensorComparison allCofibrant).app ((Lw).obj X, (Lw).obj Y) =
      μ Qm X Y ≫ (Functor.Monoidal.μIso Qs X Y).inv := by
  let := derivedTensorLift allCofibrant
  let := strongTensorLift (V := V)
  have hh := Localization.liftNatTrans_app ((Lw).prod Lw)
    ((weakEquivalences V).prod (weakEquivalences V)) (tensor V ⋙ Lw) (tensor V ⋙ Lw)
    (derivedTensor (V := V)) (strongTensor (V := V)) (𝟙 (tensor V ⋙ Lw)) (X, Y)
  rw [NatTrans.id_app, Category.id_comp] at hh
  exact hh

variable (C) in
/-- On an all-cofibrant base, the derived and strong homotopy categories agree on objects
and on morphisms out of the localized unit. -/
@[implicit_reducible]
noncomputable def homotopyCategoryToStrong (allCofibrant : ∀ X : V, IsCofibrant X) :
    homotopyCategory Qm C ⥤ homotopyCategory Qs C where
  obj x := x
  map f := f
  map_id _ := rfl
  map_comp {x y z} f g := by
    let A := (show C from x) ⟶[V] y
    let B := (show C from y) ⟶[V] z
    let m := (Lw).map (eComp V (show C from x) y z)
    let P : K × K := ((Lw).obj (𝟙_ V), (Lw).obj (𝟙_ V))
    let R : K × K := ((Lw).obj A, (Lw).obj B)
    let fg : P ⟶ R := (f, g)
    let d : (Lw).obj (𝟙_ V) ⟶ (derivedTensor (V := V)).obj P := (λ_ (𝟙_ Hd)).inv
    let ds : (Lw).obj (𝟙_ V) ⟶ (strongTensor (V := V)).obj P := (λ_ (𝟙_ S)).inv
    have hunitD : d ≫ μ Qm (𝟙_ V) (𝟙_ V) = (Lw).map (λ_ (𝟙_ V)).inv := by
      have hh := left_unitality_inv Qm (𝟙_ V)
      rw [DerivedMonoidalLocalization.ε_eq] at hh
      have hid : (𝟙 ((Qm).obj (𝟙_ V))) ▷ ((Qm).obj (𝟙_ V)) =
          𝟙 (((Qm).obj (𝟙_ V)) ⊗ ((Qm).obj (𝟙_ V))) := id_whiskerRight _ _
      rw [hid] at hh
      rw [show 𝟙 (((Qm).obj (𝟙_ V)) ⊗ ((Qm).obj (𝟙_ V))) ≫ μ Qm (𝟙_ V) (𝟙_ V) =
        μ Qm (𝟙_ V) (𝟙_ V) from Category.id_comp _] at hh
      exact hh
    have hunitS : ds ≫ μ Qs (𝟙_ V) (𝟙_ V) = (Lw).map (λ_ (𝟙_ V)).inv := by
      have hh := left_unitality_inv Qs (𝟙_ V)
      rw [show ε Qs = 𝟙 _ from rfl, id_whiskerRight, Category.id_comp] at hh
      exact hh
    have hdiag : d ≫ (tensorComparison allCofibrant).app P = ds := by
      change d ≫ (tensorComparison allCofibrant).app ((Lw).obj (𝟙_ V), (Lw).obj (𝟙_ V)) = ds
      rw [tensorComparison_app, ← Category.assoc, hunitD, ← hunitS, Category.assoc]
      rw [show μ Qs (𝟙_ V) (𝟙_ V) ≫ (Functor.Monoidal.μIso Qs (𝟙_ V) (𝟙_ V)).inv =
        𝟙 _ from (Functor.Monoidal.μIso Qs _ _).hom_inv_id]
      exact Category.comp_id ds
    have hcomp : (tensorComparison allCofibrant).app R ≫ μ Qs A B = μ Qm A B := by
      change (tensorComparison allCofibrant).app ((Lw).obj A, (Lw).obj B) ≫ μ Qs A B =
        μ Qm A B
      rw [tensorComparison_app, Category.assoc]
      rw [show (Functor.Monoidal.μIso Qs A B).inv ≫ μ Qs A B = 𝟙 _ from
        (Functor.Monoidal.μIso Qs A B).inv_hom_id]
      exact Category.comp_id (show (derivedTensor (V := V)).obj R ⟶ (Lw).obj (A ⊗ B) from
        μ Qm A B)
    change (d ≫ (derivedTensor (V := V)).map fg) ≫ μ Qm A B ≫ m =
      (ds ≫ (strongTensor (V := V)).map fg) ≫ μ Qs A B ≫ m
    rw [Category.assoc, Category.assoc, ← hcomp, ← hdiag]
    simp only [Category.assoc, (tensorComparison allCofibrant).naturality_assoc]

instance (allCofibrant : ∀ X : V, IsCofibrant X) :
    (homotopyCategoryToStrong C allCofibrant).IsEquivalence where
  faithful := ⟨fun h ↦ h⟩
  full := ⟨fun f ↦ ⟨f, rfl⟩⟩
  essSurj := ⟨fun x ↦ ⟨x, ⟨Iso.refl _⟩⟩⟩

omit [IsCofibrant (𝟙_ V)] in
/-- The comparison sends the derived class of a morphism to its strong class. -/
theorem homotopyCategoryToStrong_map_homotopyArrow (allCofibrant : ∀ X : V, IsCofibrant X)
    {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    (homotopyCategoryToStrong C allCofibrant).map (homotopyArrow Qm f) = homotopyArrow Qs f :=
  rfl

omit [IsCofibrant (𝟙_ V)] in
/-- The comparison commutes strictly with the functors induced by an enriched functor. -/
theorem homotopyFunctor_comp_toStrong (allCofibrant : ∀ X : V, IsCofibrant X)
    (F : EnrichedFunctor V C D) :
    homotopyFunctor Qm F ⋙ homotopyCategoryToStrong D allCofibrant =
      homotopyCategoryToStrong C allCofibrant ⋙ homotopyFunctor Qs F :=
  rfl

omit [IsCofibrant (𝟙_ V)] in
/-- On an all-cofibrant base, equivalences in the sense of HTT Definition A.3.2.9 are the
same for the derived and the strong monoidal localization. -/
theorem isEnrichedEquivalence_derived_iff (allCofibrant : ∀ X : V, IsCofibrant X) {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    IsEnrichedEquivalence Qm f ↔ IsEnrichedEquivalence Qs f := by
  change IsIso (homotopyArrow Qm f) ↔ IsIso (homotopyArrow Qs f)
  rw [← homotopyCategoryToStrong_map_homotopyArrow allCofibrant f]
  exact (isIso_iff_of_reflects_iso _ _).symm

omit [IsCofibrant (𝟙_ V)] in
/-- On an all-cofibrant base, local fibrations in the sense of HTT Definition A.3.2.9 are
the same for the derived and the strong monoidal localization. -/
theorem isLocalFibration_derived_iff_strong (allCofibrant : ∀ X : V, IsCofibrant X)
    (F : EnrichedFunctor V C D) :
    IsLocalFibration Qm F ↔ IsLocalFibration Qs F := by
  let ΦC := homotopyCategoryToStrong C allCofibrant
  let ΦD := homotopyCategoryToStrong D allCofibrant
  let hΦC : ΦC.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful ΦC
  let hΦD : ΦD.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful ΦD
  have key : OrdinaryCat.IsIsofibration (homotopyFunctor Qm F) ↔
      OrdinaryCat.IsIsofibration (homotopyFunctor Qs F) := by
    constructor
    · intro hl x y e
      obtain ⟨x', h, g, hg⟩ := hl x y (hΦD.preimageIso e)
      refine ⟨x', h, ΦC.mapIso g, ?_⟩
      have := congrArg ΦD.map hg
      rw [ΦD.map_comp, eqToHom_map] at this
      exact this.trans (hΦD.map_preimage e.hom)
    · intro hl x y e
      obtain ⟨x', h, g, hg⟩ := hl x y (ΦD.mapIso e)
      refine ⟨x', h, hΦC.preimageIso g, hΦD.map_injective ?_⟩
      rw [ΦD.map_comp, eqToHom_map]
      change (homotopyFunctor Qs F).map (ΦC.map (hΦC.preimage g.hom)) ≫ _ = _
      rw [hΦC.map_preimage]
      exact hg
  exact ⟨fun h ↦ ⟨h.1, key.1 h.2⟩, fun h ↦ ⟨h.1, key.2 h.2⟩⟩

omit [IsCofibrant (𝟙_ V)] in
/-- On an all-cofibrant base, condition (2) of HTT Definition A.3.2.1 is the same for the
derived and the strong homotopy categories. -/
theorem essSurj_homotopyFunctor_derived_iff (allCofibrant : ∀ X : V, IsCofibrant X)
    (F : EnrichedFunctor V C D) :
    (homotopyFunctor Qm F).EssSurj ↔ (homotopyFunctor Qs F).EssSurj := by
  let hΦD : (homotopyCategoryToStrong D allCofibrant).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  constructor
  · intro h
    exact ⟨fun y ↦ ⟨(homotopyFunctor Qm F).objPreimage y,
      ⟨(homotopyCategoryToStrong D allCofibrant).mapIso
        ((homotopyFunctor Qm F).objObjPreimageIso y)⟩⟩⟩
  · intro h
    exact ⟨fun y ↦ ⟨(homotopyFunctor Qs F).objPreimage y,
      ⟨hΦD.preimageIso ((homotopyFunctor Qs F).objObjPreimageIso y)⟩⟩⟩

omit [IsCofibrant (𝟙_ V)] in
attribute [local instance] enrichedCategory in
/-- On an all-cofibrant base, the Book's enriched weak equivalences of A.3.2.1, formed
with the strong monoidal localization, are the functors inducing an equivalence of the
derived homotopy enrichments. -/
theorem enrichedWeakEquivalences_iff_derived (allCofibrant : ∀ X : V, IsCofibrant X)
    {C D : EnrichedCat.{w, u, o} V} (F : C ⟶ D) :
    enrichedWeakEquivalences V F ↔
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (LeanFormalizations.Quasicategories.enrichedFunctorTransport Qm F) := by
  rw [derivedEnrichedEquivalence_iff, enrichedWeakEquivalences_iff_homotopyFunctor,
    essSurj_homotopyFunctor_derived_iff allCofibrant]

end AllCofibrant

end HigherToposTheory.EnrichedModel
