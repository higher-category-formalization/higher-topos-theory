module

public import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
public import HigherToposTheory.Chapter3.EnrichedModel.LargeEnrichedWeakEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedEnrichedEquivalence
public import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment

/-!
# Quillen equivalences and weak equivalences of enriched categories

[HTT Proposition A.3.1.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873), printed
p. 855, with the comparison map `F (S ⊗ X) ⟶ S ⊗ F X` in the direction of
[Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938).

Let `F ⊣ G` be a Quillen adjunction of `S`-enriched model categories `C` and `D` such that `G` is
an `S`-enriched functor and all objects of `C` are cofibrant. Then `G` restricts to an enriched
functor `D° ⥤ C°` of the full subcategories of bifibrant objects. If the comparison maps are weak
equivalences for cofibrant `X` and `S`, then `(F, G)` is a Quillen equivalence if and only if
`D° ⥤ C°` is a weak equivalence of enriched categories in the sense of Definition A.3.2.1.

The Book already tests this with isomorphisms in the homotopy category of the model category `C`,
see `quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence`. Here essential surjectivity is
tested, as in the source, in the homotopy category of the enriched category `C°`. This is
the category underlying the change of enrichment of `C°` along `L : S ⥤ hS`.

The functor `L` is any localization at the weak equivalences with a lax monoidal structure whose
unit comparison `1 ⟶ L 1` is invertible. No comparison of tensor products has to be invertible.
This is weaker than the source text, where `L` is monoidal, which fails in general, see
[Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356).
If the weak equivalences of `S` are stable under tensor products, then the localization of
the Book applies.

Condition (1) is also stated as in HTT Proposition A.2.5.1, that the left derived functor is an
equivalence, and condition (2) also as a genuine equivalence of `hS`-enriched categories: after
change of enrichment along `L`, the functor `D° ⥤ C°` has an enriched quasi-inverse with both
comparison isomorphisms.

The categories `C` and `D` may be large and need not have the same universes, as in
[HTT Remark A.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe s v u v₁ u₁ v₂ u₂ v' u'

namespace HigherToposTheory

section Restriction

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type u₁} [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory V D]
  {F : C ⥤ D} {G : EnrichedFunctor V D C} {adj : F ⊣ enrichedUnderlying G}

/-- The enriched functor `D° ⥤ C°` given by an enriched right Quillen functor `G`, if all objects
of `C` are cofibrant. -/
def IsQuillenAdjunction.bifibrantRestriction (q : IsQuillenAdjunction adj)
    (allCofibrant : ∀ X : C, IsCofibrant X) :
    EnrichedFunctor V (BifibrantObject D) (BifibrantObject C) where
  obj X := ⟨G.obj X.obj, allCofibrant _, q.isFibrant_obj X.obj⟩
  map X Y := G.map X.obj Y.obj
  map_id X := G.map_id X.obj
  map_comp X Y Z := G.map_comp X.obj Y.obj Z.obj

end Restriction

namespace EnrichedModel

section HomotopyCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {V' : Type u'} [Category.{v'} V'] [MonoidalCategory V'] (L : V ⥤ V') [L.LaxMonoidal]

/-- The functor from the category underlying an enriched category to the category underlying its
change of enrichment along `L`. For a localization `L` this is `C ⥤ hC`. -/
def toChangedEnrichment (B : Type u₁) [Category.{v₁} B] [EnrichedOrdinaryCategory V B] :
    B ⥤ ForgetEnrichment V' (TransportEnrichment L B) where
  obj X := ForgetEnrichment.of V' (show TransportEnrichment L B from X)
  map {X Y} f := ForgetEnrichment.homOf V' (C := TransportEnrichment L B)
    (Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv V f))
  map_id X := by
    rw [eHomEquiv_id]
    exact ForgetEnrichment.homOf_eId V' (C := TransportEnrichment L B) X
  map_comp {X Y Z} f g := by
    rw [← ForgetEnrichment.homOf_comp]
    refine congrArg (ForgetEnrichment.homOf V') ?_
    let ε := Functor.LaxMonoidal.ε L
    change ε ≫ L.map (eHomEquiv V (f ≫ g)) =
      (λ_ (𝟙_ V')).inv ≫ ((ε ≫ L.map (eHomEquiv V f)) ⊗ₘ (ε ≫ L.map (eHomEquiv V g))) ≫
        Functor.LaxMonoidal.μ L _ _ ≫ L.map (eComp V X Y Z)
    rw [eHomEquiv_comp, L.map_comp, L.map_comp, ← Category.assoc,
      ← Functor.LaxMonoidal.left_unitality_inv, Category.assoc, Category.assoc,
      Category.assoc, ← Functor.LaxMonoidal.μ_natural_assoc,
      leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc, tensorHom_comp_tensorHom_assoc]

variable [IsIso (Functor.LaxMonoidal.ε L)]

theorem toChangedEnrichment_map_eq_iff {B : Type u₁} [Category.{v₁} B]
    [EnrichedOrdinaryCategory V B] {X Y : B} (f g : X ⟶ Y) :
    (toChangedEnrichment L B).map f = (toChangedEnrichment L B).map g ↔
      L.map (eHomEquiv V f) = L.map (eHomEquiv V g) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrArg (ForgetEnrichment.homTo V') h
    exact (cancel_epi (Functor.LaxMonoidal.ε L)).1 h'
  · exact congrArg (ForgetEnrichment.homOf V' (C := TransportEnrichment L B) (X := X) (Y := Y))
      (congrArg (Functor.LaxMonoidal.ε L ≫ ·) h)

variable [ModelCategory V] [L.IsLocalization (weakEquivalences V)]
  {A : Type u₁} [Category.{v₁} A] [ModelCategory A] [EnrichedOrdinaryCategory V A]
  {H : Type u₂} [Category.{v₂} H] (Q : A ⥤ H) [Q.IsLocalization (weakEquivalences A)]

include L in
omit [MonoidalCategory V'] [L.LaxMonoidal] [IsIso (Functor.LaxMonoidal.ε L)] in
/-- Two morphisms from a cofibrant to a fibrant object agree in the homotopy category of `A` if
and only if the corresponding points of the mapping object agree in the homotopy category of the
enriching category. -/
theorem localization_map_eq_iff_eHomEquiv (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    {X Y : A} [IsCofibrant X] [IsFibrant Y] (f g : X ⟶ Y) :
    Q.map f = Q.map g ↔ L.map (eHomEquiv V f) = L.map (eHomEquiv V g) := by
  have h₁ : Q.map f = Q.map g ↔
      (weakEquivalences A).Q.map f = (weakEquivalences A).Q.map g :=
    (areEqualizedByLocalization_iff Q (weakEquivalences A) f g).symm
  have h₂ : L.map (eHomEquiv V f) = L.map (eHomEquiv V g) ↔
      (weakEquivalences V).Q.map (eHomEquiv V f) = (weakEquivalences V).Q.map (eHomEquiv V g) :=
    (areEqualizedByLocalization_iff L (weakEquivalences V) _ _).symm
  rw [h₁, h₂, ← M.unitLocalizedHomEquiv_map, ← M.unitLocalizedHomEquiv_map]
  exact (M.unitLocalizedHomEquiv X Y).injective.eq_iff.symm

/-- Every morphism in the homotopy category of `A°` as an enriched category comes from `A`. -/
theorem toChangedEnrichment_map_surjective (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    (X Y : BifibrantObject A) :
    Function.Surjective ((toChangedEnrichment L (BifibrantObject A)).map (X := X) (Y := Y)) := by
  intro k
  let := M.hom_isFibrant (X := X.obj) (Y := Y.obj)
  obtain ⟨a, ha⟩ := map_surjective_of_isLocalization L (𝟙_ V) (X.obj ⟶[V] Y.obj)
    (inv (Functor.LaxMonoidal.ε L) ≫ ForgetEnrichment.homTo V' k)
  refine ⟨(eHomEquiv V (C := BifibrantObject A)).symm a, ?_⟩
  change ForgetEnrichment.homOf V' (Functor.LaxMonoidal.ε L ≫
    L.map (eHomEquiv V ((eHomEquiv V (C := BifibrantObject A)).symm a))) = k
  rw [Equiv.apply_symm_apply, ha]
  exact congrArg (ForgetEnrichment.homOf V') (IsIso.hom_inv_id_assoc _ _)

/-- The homotopy category of a model category and the homotopy category of its enriched
subcategory of bifibrant objects have the same isomorphisms between bifibrant objects. -/
theorem nonempty_iso_toChangedEnrichment_iff (M : EnrichedModelTensors V A) [IsCofibrant (𝟙_ V)]
    (X Y : BifibrantObject A) :
    Nonempty ((toChangedEnrichment L (BifibrantObject A)).obj X ≅
      (toChangedEnrichment L (BifibrantObject A)).obj Y) ↔
        Nonempty (Q.obj X.obj ≅ Q.obj Y.obj) := by
  let Φ := toChangedEnrichment L (BifibrantObject A)
  have key {X Y : BifibrantObject A} (f g : X ⟶ Y) :
      Φ.map f = Φ.map g ↔ Q.map f.hom = Q.map g.hom :=
    (toChangedEnrichment_map_eq_iff L f g).trans
      (localization_map_eq_iff_eHomEquiv L Q M f.hom g.hom).symm
  constructor
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := toChangedEnrichment_map_surjective L M X Y e.hom
    obtain ⟨g, hg⟩ := toChangedEnrichment_map_surjective L M Y X e.inv
    refine ⟨⟨Q.map f.hom, Q.map g.hom, ?_, ?_⟩⟩
    · rw [← Q.map_comp, ← Q.map_id]
      refine (key (f ≫ g) (𝟙 X)).1 ?_
      rw [Φ.map_comp, Φ.map_id]
      exact (congrArg₂ (· ≫ ·) hf hg).trans e.hom_inv_id
    · rw [← Q.map_comp, ← Q.map_id]
      refine (key (g ≫ f) (𝟙 Y)).1 ?_
      rw [Φ.map_comp, Φ.map_id]
      exact (congrArg₂ (· ≫ ·) hg hf).trans e.inv_hom_id
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := map_surjective_of_isLocalization Q X.obj Y.obj e.hom
    obtain ⟨g, hg⟩ := map_surjective_of_isLocalization Q Y.obj X.obj e.inv
    let f' : X ⟶ Y := ObjectProperty.homMk f
    let g' : Y ⟶ X := ObjectProperty.homMk g
    refine ⟨⟨Φ.map f', Φ.map g', ?_, ?_⟩⟩
    · rw [← Φ.map_comp, ← Φ.map_id]
      refine (key (f' ≫ g') (𝟙 X)).2 ?_
      change Q.map (f ≫ g) = Q.map (𝟙 _)
      rw [Q.map_comp, hf, hg, e.hom_inv_id, Q.map_id]
    · rw [← Φ.map_comp, ← Φ.map_id]
      refine (key (g' ≫ f') (𝟙 Y)).2 ?_
      change Q.map (g ≫ f) = Q.map (𝟙 _)
      rw [Q.map_comp, hg, hf, e.inv_hom_id, Q.map_id]

end HomotopyCategory

section Main

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {V' : Type u'} [Category.{v'} V'] [MonoidalCategory V']
  (L : V ⥤ V') [L.LaxMonoidal] [IsIso (Functor.LaxMonoidal.ε L)]
  [L.IsLocalization (weakEquivalences V)]
  {C : Type u₁} [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory V C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory V D]
  {F : C ⥤ D} {G : EnrichedFunctor V D C} {adj : F ⊣ enrichedUnderlying G}

/-- The two tests for the restriction of `G` to bifibrant objects agree: essential surjectivity
can be tested in the homotopy category of the model category `C` or of the enriched
category `C°`. -/
theorem isEnrichedWeakEquivalence_bifibrantRestriction_iff (M : EnrichedModelTensors V C)
    [IsCofibrant (𝟙_ V)] (q : IsQuillenAdjunction adj)
    (allCofibrant : ∀ X : C, IsCofibrant X) :
    IsEnrichedWeakEquivalence L (weakEquivalences V) (q.bifibrantRestriction allCofibrant) ↔
      IsBifibrantEnrichedWeakEquivalence (V := V) (G := G) := by
  let R := q.bifibrantRestriction allCofibrant
  have hiso (X : BifibrantObject D) (Y : BifibrantObject C) :=
    nonempty_iso_toChangedEnrichment_iff L (weakEquivalences C).Q M (R.obj X) Y
  refine and_congr (forall_congr' fun X ↦ forall_congr' fun Y ↦ (weakEquivalence_iff _).symm)
    ⟨fun h X ↦ ?_, fun h ↦ ⟨fun X ↦ ?_⟩⟩
  · obtain ⟨Y, ⟨e⟩⟩ := h.mem_essImage ((toChangedEnrichment L (BifibrantObject C)).obj X)
    let Y' : BifibrantObject D :=
      ForgetEnrichment.to V' (C := TransportEnrichment L (BifibrantObject D)) Y
    exact ⟨Y', (hiso Y' X).1 ⟨e⟩⟩
  · let X' : BifibrantObject C :=
      ForgetEnrichment.to V' (C := TransportEnrichment L (BifibrantObject C)) X
    obtain ⟨Y, hY⟩ := h X'
    obtain ⟨e⟩ := (hiso Y X').2 hY
    exact ⟨(toChangedEnrichment L (BifibrantObject D)).obj Y, ⟨e⟩⟩

end Main

section EnrichedModelCategories

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]
  {C : Type u₁} [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory S C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory S D]
  {F : C ⥤ D} {G : EnrichedFunctor S D C} {adj : F ⊣ enrichedUnderlying G}

/-- **HTT Proposition A.3.1.10**, with the comparison map in the direction of Hub #2938.
Let `F ⊣ G` be a Quillen adjunction between `S`-enriched model categories whose right adjoint is
an `S`-enriched functor. Suppose that every object of `C` is cofibrant and that
`F (K ⊗ X) ⟶ K ⊗ F X` is a weak equivalence for all cofibrant `X` and `K`. Then `(F, G)` is a
Quillen equivalence if and only if `G` gives a weak equivalence of `S`-enriched categories
`D° ⥤ C°`. The homotopy category of an `S`-enriched category is formed with a lax monoidal
localization `L` of `S` whose unit comparison is invertible. -/
theorem quillenEquivalence_iff_isEnrichedWeakEquivalence
    {S' : Type u'} [Category.{v'} S'] [MonoidalCategory S'] (L : S ⥤ S') [L.LaxMonoidal]
    [IsIso (Functor.LaxMonoidal.ε L)] [L.IsLocalization (weakEquivalences S)]
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    q.WeakEquivalenceCriterion ↔
      IsEnrichedWeakEquivalence L (weakEquivalences S) (q.bifibrantRestriction allCofibrant) := by
  have hS : IsCofibrant (𝟙_ S) := IsMonoidalModelCategory.isCofibrant_unit
  rw [isEnrichedWeakEquivalence_bifibrantRestriction_iff L (hC.modelTensors T) q allCofibrant]
  refine quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence (hC.modelTensors T) adj
    (hD.modelTensors T') q hS allCofibrant fun X K _ _ ↦ ?_
  rw [T.enrichedTensorMate_modelTensors hC hD T']
  exact hβ X K

/-- **HTT Proposition A.3.1.10** for a monoidal model category whose weak equivalences are stable
under tensor products. The weak equivalences are those of the Book's category of `S`-enriched
categories, after lifting the types of objects to a common universe as in Remark A.3.1.11. -/
theorem quillenEquivalence_iff_enrichedWeakEquivalences [(weakEquivalences S).IsMonoidal]
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    letI := objectULiftEnrichment.{v, u, u₂, u₁} S (BifibrantObject D)
    letI := objectULiftEnrichment.{v, u, u₁, u₂} S (BifibrantObject C)
    letI := enrichedCategory.{max u₂ u₁, v, u} S
    q.WeakEquivalenceCriterion ↔
      enrichedWeakEquivalences S
        (show EnrichedCat.of S (ULift.{u₁} (BifibrantObject D)) ⟶
          EnrichedCat.of S (ULift.{u₂} (BifibrantObject C)) from
            objectULiftFunctor (q.bifibrantRestriction allCofibrant)) :=
  (quillenEquivalence_iff_isEnrichedWeakEquivalence (homotopyBase S) hC hD q allCofibrant T T'
    hβ).trans (enrichedWeakEquivalences_objectULift_iff _).symm

/-- **HTT Proposition A.3.1.10**, with condition (1) that the left derived functor of `F` is an
equivalence of homotopy categories. The hypotheses are those of
`quillenEquivalence_iff_isEnrichedWeakEquivalence`. -/
theorem leftDerived_isEquivalence_iff_isEnrichedWeakEquivalence
    {S' : Type u'} [Category.{v'} S'] [MonoidalCategory S'] (L : S ⥤ S') [L.LaxMonoidal]
    [IsIso (Functor.LaxMonoidal.ε L)] [L.IsLocalization (weakEquivalences S)]
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    q.leftDerived.IsEquivalence ↔
      IsEnrichedWeakEquivalence L (weakEquivalences S) (q.bifibrantRestriction allCofibrant) :=
  q.left_isEquivalence_iff_criterion.trans
    (quillenEquivalence_iff_isEnrichedWeakEquivalence L hC hD q allCofibrant T T' hβ)

/-- **HTT Proposition A.3.1.10**, with condition (2) as an equivalence of `hS`-enriched
categories. Under the hypotheses of `quillenEquivalence_iff_isEnrichedWeakEquivalence`, the left
derived functor of `F` is an equivalence if and only if the functor `D° ⥤ C°` given by `G`
has, after change of enrichment along the localization `L : S ⥤ hS`, an enriched quasi-inverse
with both comparison isomorphisms. -/
theorem leftDerived_isEquivalence_iff_isEquivalence
    {S' : Type u'} [Category.{v'} S'] [MonoidalCategory S'] (L : S ⥤ S') [L.LaxMonoidal]
    [IsIso (Functor.LaxMonoidal.ε L)] [L.IsLocalization (weakEquivalences S)]
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    q.leftDerived.IsEquivalence ↔
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (enrichedFunctorTransport L (q.bifibrantRestriction allCofibrant)) := by
  rw [leftDerived_isEquivalence_iff_isEnrichedWeakEquivalence L hC hD q allCofibrant T T' hβ,
    localizedEnrichedEquivalence_iff]
  exact and_congr (forall_congr' fun X ↦ forall_congr' fun Y ↦ (weakEquivalence_iff _).symm)
    Iff.rfl

end EnrichedModelCategories

section Simplicial

local instance enrichedQuillenKanModel : ModelCategory SSet.{s} := kanQuillenModelCategory

local instance enrichedQuillenKanMonoidal : (weakEquivalences SSet.{s}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{s}.IsMonoidal

variable {C : Type u₁} [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory SSet.{s} C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory SSet.{s} D]
  {F : C ⥤ D} {G : EnrichedFunctor SSet.{s} D C} {adj : F ⊣ enrichedUnderlying G}

/-- **HTT Proposition A.3.1.10** for simplicial model categories. By Remark A.3.1.9 the
comparison maps are weak equivalences, so they do not appear in the hypotheses. -/
theorem quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial
    (hC : IsSimplicialModelCategory.{s} C) (hD : IsSimplicialModelCategory.{s} D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X) :
    q.WeakEquivalenceCriterion ↔
      IsEnrichedWeakEquivalence (homotopyBase SSet.{s}) (weakEquivalences SSet.{s})
        (q.bifibrantRestriction allCofibrant) := by
  have := kanQuillen_isMonoidalModelCategory.{s}
  have hC' := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hC
  have hD' := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hD
  obtain ⟨T⟩ := hC'.tensored
  obtain ⟨T'⟩ := hD'.tensored
  exact quillenEquivalence_iff_isEnrichedWeakEquivalence (homotopyBase SSet.{s}) hC' hD' q
    allCofibrant T T' fun X K _ _ ↦ T.tensorMate_weakEquivalence hC hD q T' X K

/-- **HTT Proposition A.3.1.10** for simplicial model categories, with condition (1) that the left
derived functor is an equivalence and condition (2) that `D° ⥤ C°` becomes an equivalence of
categories enriched in the homotopy category of simplicial sets. -/
theorem leftDerived_isEquivalence_iff_isEquivalence_simplicial
    (hC : IsSimplicialModelCategory.{s} C) (hD : IsSimplicialModelCategory.{s} D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X) :
    q.leftDerived.IsEquivalence ↔
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (enrichedFunctorTransport (homotopyBase SSet.{s})
          (q.bifibrantRestriction allCofibrant)) := by
  rw [q.left_isEquivalence_iff_criterion,
    quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial hC hD q allCofibrant,
    localizedEnrichedEquivalence_iff]
  exact and_congr (forall_congr' fun X ↦ forall_congr' fun Y ↦ (weakEquivalence_iff _).symm)
    Iff.rfl

end Simplicial

end EnrichedModel

end HigherToposTheory
