module

public import HigherToposTheory.Chapter3.EnrichedModel.DerivedInversion
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedEnrichedEquivalence
public import HigherToposTheory.Chapter3.OrdinaryIsofibration

/-!
# Equivalences, locally fibrant categories and local fibrations

[HTT Definition A.3.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879),
April 2017, printed p. 861. A morphism of an enriched category is a map from the
tensor unit to a Hom object. Its class lives in the category underlying the
enrichment obtained from a lax monoidal functor `L` on the base. The printed notions
are the case in which `L` localizes the base at its weak equivalences.

When the printed strong monoidal localization exists, the weak equivalences are stable
under tensoring (`weakEquivalences_isMonoidal_of_monoidalLocalization`), and `L` can be
taken to be the canonical localization `homotopyBase V`. Keeping `L` as a parameter lets
the same definitions apply to a derived localization that is only lax monoidal.
Objects of the two enriched categories may lie in different universes.
-/

@[expose] public section

open CategoryTheory MonoidalCategory HomotopicalAlgebra
open CategoryTheory.Functor.LaxMonoidal
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

namespace HigherToposTheory.EnrichedModel

universe w u w' u' o p q

section HomConditions

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  {C : Type o} {D : Type p} {E : Type q}
  [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

variable (V C) in
/-- HTT Definition A.3.2.9: every mapping object is fibrant in the base. -/
def IsLocallyFibrant : Prop :=
  ∀ x y : C, IsFibrant (x ⟶[V] y)

/-- Condition (i) of a local fibration: every map of mapping objects is a fibration. -/
def HasHomFibrations (F : EnrichedFunctor V C D) : Prop :=
  ∀ x y : C, Fibration (F.map x y)

theorem HasHomFibrations.comp {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D E}
    (hF : HasHomFibrations F) (hG : HasHomFibrations G) :
    HasHomFibrations (EnrichedFunctor.comp V F G) := fun x y ↦ by
  have := hF x y
  have := hG (F.obj x) (F.obj y)
  exact inferInstanceAs (Fibration (F.map x y ≫ G.map (F.obj x) (F.obj y)))

/-- The source of a functor satisfying condition (i) over a locally fibrant target
is locally fibrant. -/
theorem HasHomFibrations.isLocallyFibrant {F : EnrichedFunctor V C D} (hF : HasHomFibrations F)
    (hD : IsLocallyFibrant V D) : IsLocallyFibrant V C := fun x y ↦ by
  have := hF x y
  have := hD (F.obj x) (F.obj y)
  exact isFibrant_of_fibration (F.map x y)

end HomConditions

section Classes

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {H : Type u'} [Category.{w'} H] [MonoidalCategory H] (L : V ⥤ H) [L.LaxMonoidal]
  {C : Type o} {D : Type p} {E : Type q}
  [EnrichedCategory V C] [EnrichedCategory V D] [EnrichedCategory V E]

variable (C) in
/-- The ordinary category underlying the enrichment obtained from `L`. If `L` is the
localization at the weak equivalences, this is the underlying category of `hC`. -/
abbrev homotopyCategory : Type o := ForgetEnrichment H (TransportEnrichment L C)

/-- An object of the original enriched category, regarded in its homotopy category. -/
abbrev homotopyObject (x : C) : homotopyCategory L C :=
  ForgetEnrichment.of H (C := TransportEnrichment L C) x

/-- The class `[f]` of a morphism of the enriched category. -/
def homotopyArrow {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    homotopyObject L x ⟶ homotopyObject L y :=
  ForgetEnrichment.homOf H (ε L ≫ L.map f)

/-- The ordinary functor on homotopy categories induced by an enriched functor. -/
abbrev homotopyFunctor (F : EnrichedFunctor V C D) : homotopyCategory L C ⥤ homotopyCategory L D :=
  (enrichedFunctorTransport L F).forget

/-- HTT Definition A.3.2.9: a morphism is an equivalence if its class is an isomorphism
in the homotopy category. -/
def IsEnrichedEquivalence {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) : Prop :=
  IsIso (homotopyArrow L f)

/-- HTT Definition A.3.2.9: a local fibration is a fibration on each mapping object
and induces a quasi-fibration of homotopy categories in the sense of A.3.2.7. -/
structure IsLocalFibration [ModelCategory V] (F : EnrichedFunctor V C D) : Prop where
  /-- Condition (i). -/
  hom_fibration : HasHomFibrations F
  /-- Condition (ii). -/
  isIsofibration : OrdinaryCat.IsIsofibration (homotopyFunctor L F)

@[simp]
theorem homotopyArrow_eId (x : C) : homotopyArrow L (eId V x) = 𝟙 (homotopyObject L x) :=
  ForgetEnrichment.homOf_eId H (show TransportEnrichment L C from x)

/-- The class of a composite is the composite of the classes. -/
theorem homotopyArrow_comp {x y z : C} (f : 𝟙_ V ⟶ (x ⟶[V] y)) (g : 𝟙_ V ⟶ (y ⟶[V] z)) :
    homotopyArrow L f ≫ homotopyArrow L g =
      homotopyArrow L ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y z) := by
  refine (ForgetEnrichment.homOf_comp H (X := (show TransportEnrichment L C from x))
    (Y := (show TransportEnrichment L C from y)) (Z := (show TransportEnrichment L C from z))
    (ε L ≫ L.map f) (ε L ≫ L.map g)).symm.trans ?_
  refine congrArg (ForgetEnrichment.homOf H (X := (show TransportEnrichment L C from x))
    (Y := (show TransportEnrichment L C from z))) ?_
  change (λ_ (𝟙_ H)).inv ≫ ((ε L ≫ L.map f) ⊗ₘ (ε L ≫ L.map g)) ≫
    μ L _ _ ≫ L.map (eComp V x y z) = ε L ≫ L.map ((λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y z)
  have h : (λ_ (𝟙_ H)).inv ≫ (ε L ⊗ₘ ε L) ≫ μ L (𝟙_ V) (𝟙_ V) = ε L ≫ L.map (λ_ (𝟙_ V)).inv := by
    rw [← cancel_mono (L.map (λ_ (𝟙_ V)).hom), Category.assoc, Category.assoc, Category.assoc,
      ← L.map_comp, Iso.inv_hom_id, L.map_id, Category.comp_id,
      ← Functor.LaxMonoidal.tensorUnit_whiskerLeft_comp_leftUnitor_hom, leftUnitor_naturality,
      Iso.inv_hom_id_assoc]
  rw [← tensorHom_comp_tensorHom_assoc, μ_natural_assoc, ← L.map_comp, reassoc_of% h,
    ← L.map_comp]

/-- An enriched functor acts on classes by its maps of mapping objects. -/
theorem homotopyFunctor_map_homotopyArrow (F : EnrichedFunctor V C D) {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    (homotopyFunctor L F).map (homotopyArrow L f) = homotopyArrow L (f ≫ F.map x y) := by
  refine congrArg (ForgetEnrichment.homOf H (X := (show TransportEnrichment L D from F.obj x))
    (Y := (show TransportEnrichment L D from F.obj y))) ?_
  change (ε L ≫ L.map f) ≫ L.map (F.map x y) = ε L ≫ L.map (f ≫ F.map x y)
  rw [Category.assoc, L.map_comp]

variable {L}

theorem IsEnrichedEquivalence.map (F : EnrichedFunctor V C D) {x y : C}
    {f : 𝟙_ V ⟶ (x ⟶[V] y)} (hf : IsEnrichedEquivalence L f) :
    IsEnrichedEquivalence L (f ≫ F.map x y) := by
  have : IsIso (homotopyArrow L f) := hf
  rw [IsEnrichedEquivalence, ← homotopyFunctor_map_homotopyArrow]
  exact (homotopyFunctor L F).map_isIso _

theorem isEnrichedEquivalence_eId (x : C) : IsEnrichedEquivalence L (eId V x) := by
  rw [IsEnrichedEquivalence, homotopyArrow_eId]
  infer_instance

/-- A morphism with a strict two-sided inverse is an equivalence, for every `L`. -/
theorem isEnrichedEquivalence_of_inverse {x y : C} (f : 𝟙_ V ⟶ (x ⟶[V] y))
    (g : 𝟙_ V ⟶ (y ⟶[V] x))
    (hfg : (λ_ (𝟙_ V)).inv ≫ (f ⊗ₘ g) ≫ eComp V x y x = eId V x)
    (hgf : (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫ eComp V y x y = eId V y) :
    IsEnrichedEquivalence L f :=
  ⟨homotopyArrow L g, by rw [homotopyArrow_comp, hfg, homotopyArrow_eId],
    by rw [homotopyArrow_comp, hgf, homotopyArrow_eId]⟩

/-- If `L` inverts weak equivalences, an enriched functor that is a weak equivalence
on mapping objects reflects equivalences. -/
theorem isEnrichedEquivalence_map_iff [ModelCategory V] [L.IsLocalization (weakEquivalences V)]
    (F : EnrichedFunctor V C D) (hF : ∀ x y, WeakEquivalence (F.map x y)) {x y : C}
    (f : 𝟙_ V ⟶ (x ⟶[V] y)) :
    IsEnrichedEquivalence L (f ≫ F.map x y) ↔ IsEnrichedEquivalence L f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map F⟩
  let hG : (homotopyFunctor L F).FullyFaithful := underlyingFullyFaithful
    (enrichedFunctorTransport L F) fun x y ↦ Localization.inverts L (weakEquivalences V) _
      ((weakEquivalence_iff _).1 (hF x y))
  have := hG.faithful
  have := hG.full
  have : IsIso ((homotopyFunctor L F).map (homotopyArrow L f)) := by
    rw [homotopyFunctor_map_homotopyArrow]
    exact h
  exact isIso_of_reflects_iso _ (homotopyFunctor L F)

end Classes

section CanonicalLocalization

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]

/-- If the localization at the weak equivalences carries a monoidal structure for
which the localization functor is strong monoidal, as in the text before HTT A.3.2.1,
then the weak equivalences are stable under tensoring with every object. -/
theorem weakEquivalences_isMonoidal_of_monoidalLocalization {H : Type u'} [Category.{w'} H]
    [MonoidalCategory H] (L : V ⥤ H) [L.Monoidal] [L.IsLocalization (weakEquivalences V)] :
    (weakEquivalences V).IsMonoidal := by
  have key {X Y : V} (f : X ⟶ Y) : weakEquivalences V f ↔ IsIso (L.map f) :=
    (weakEquivalence_iff f).symm.trans (weakEquivalence_iff_localization_map_isIso L f)
  constructor
  · intro X Y Z f hf
    have := (key f).1 hf
    rw [key, Functor.Monoidal.map_whiskerLeft]
    infer_instance
  · intro X Y f hf Z
    have := (key f).1 hf
    rw [key, Functor.Monoidal.map_whiskerRight]
    infer_instance

variable [(weakEquivalences V).IsMonoidal]

attribute [local instance] enrichedCategory

/-- For small enriched categories the canonical case is the functor used in the
Book's weak equivalences A.3.2.1. -/
theorem homotopyFunctor_homotopyBase {C D : EnrichedCat.{w, u, w} V} (F : C ⟶ D) :
    homotopyFunctor (homotopyBase V) F = forgetHo F := rfl

/-- The canonical form of the essential surjectivity in A.3.2.1. -/
theorem enrichedWeakEquivalences_iff_homotopyFunctor {C D : EnrichedCat.{w, u, o} V}
    (F : C ⟶ D) : enrichedWeakEquivalences V F ↔
      (∀ x y, WeakEquivalence (F.map x y)) ∧ (homotopyFunctor (homotopyBase V) F).EssSurj :=
  Iff.rfl

open Limits in
/-- A map out of the walking arrow classifies an equivalence exactly when its localized
edge, as used in the invertibility hypothesis, is an isomorphism. -/
theorem isEnrichedEquivalence_iff_localizedClassifiedEdge [HasInitial V]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
    [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
    {C : EnrichedCat.{w, u, w} V} (f : walkingArrow (𝟙_ V) ⟶ C) :
    IsEnrichedEquivalence (homotopyBase V)
        (f.map WalkingArrow.Obj.source WalkingArrow.Obj.target) ↔
      IsIso (localizedClassifiedEdge f) :=
  Iff.rfl

end CanonicalLocalization

end HigherToposTheory.EnrichedModel
