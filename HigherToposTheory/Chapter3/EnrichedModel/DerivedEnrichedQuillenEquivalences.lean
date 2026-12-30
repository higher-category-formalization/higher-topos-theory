module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences
public import HigherToposTheory.Chapter3.EnrichedModel.DerivedMonoidalLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.LocalizedEnrichedEquivalence

/-!
# Quillen equivalences of enriched model categories over an arbitrary monoidal model category

[HTT Proposition A.3.1.10 and Remark A.3.1.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=873),
April 2017, printed p. 855.

Let `S` be a monoidal model category, let `C` and `D` be `S`-enriched model categories and let
`F ⊣ G` be a Quillen adjunction between the underlying model categories whose right adjoint `G`
is an `S`-enriched functor. Suppose that every object of `C` is cofibrant and that the comparison
maps are weak equivalences for all cofibrant `X ∈ C` and `K ∈ S`. Then the following are
equivalent:

1. `(F, G)` is a Quillen equivalence: its left derived functor is an equivalence;
2. the restriction `G° : D° ⥤ C°` to bifibrant objects is a weak equivalence of `S`-enriched
   categories in the sense of HTT Definition A.3.2.1;
3. the functor of `hS`-enriched categories induced by `G°` is an enriched equivalence, with an
   enriched quasi-inverse and both comparison isomorphisms.

Here `hS` is the derived right-lax monoidal homotopy category
`DerivedMonoidalLocalization.homotopyBase S`. It exists for every monoidal model category,
with no further hypothesis on `S`. The categories `C` and `D` may be large and may have
different universes, as in Remark A.3.1.11.

Both theorems are the general forms `leftDerived_isEquivalence_iff_isEnrichedWeakEquivalence`
and `leftDerived_isEquivalence_iff_isEquivalence` at `L := homotopyBase S`. What this file adds
is that a monoidal model category in the sense of A.3.1.2 meets the hypotheses of the derived
localization, so the lax monoidal structure, the invertible unit comparison and the
localization property of `homotopyBase S` are all available without further assumptions.

Two departures from the printed text are recorded on the Hub.

* The comparison map is `F (K ⊗ X) ⟶ K ⊗ F X`
  (`EnrichedTensors.tensorMate`), in the direction of
  [Hub #2938](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938).
  When only `G` is enriched, this is the comparison that exists. The printed construction
  uses an enriched action of `F`.
* The homotopy category of an enriched category is formed with the right-lax monoidal
  localization of `S`, as in
  [Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356).
  The printed strong monoidal structure need not exist.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomotopicalAlgebra
  MorphismProperty
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)

universe v u v₁ u₁ v₂ u₂

namespace HigherToposTheory

namespace IsMonoidalModelCategory

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [h : IsMonoidalModelCategory S]

include h

/-- The pushout-product axiom of a monoidal model category, in the form used by the derived
monoidal localization. -/
theorem monoidalModelPushoutProduct : EnrichedModel.MonoidalModelPushoutProduct S where
  cofibration P Q hP hQ :=
    (h.tensor.2.2 P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom) hP hQ).1
  weakEquivalence_left P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1
      ((h.tensor.2.2 P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom) hP hQ).2
        (.inl hW))).2
  weakEquivalence_right P Q hP hQ hW :=
    ((mem_trivialCofibrations_iff _).1
      ((h.tensor.2.2 P.hom Q.hom (Functor.PushoutObjObj.ofHasPushout _ P.hom Q.hom) hP hQ).2
        (.inr hW))).2

/-- The unit of a monoidal model category is cofibrant. -/
theorem isCofibrant_unit' : IsCofibrant (𝟙_ S) := h.isCofibrant_unit

/-- Tensoring on the left preserves the initial object, since it is a left adjoint. -/
theorem preservesInitial_tensorLeft (X : S) :
    PreservesColimit (Functor.empty.{0} S) (tensorLeft X) :=
  have := h.tensorLeft_isLeftAdjoint X
  have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    (Adjunction.ofIsLeftAdjoint (tensorLeft X)).leftAdjoint_preservesColimits
  inferInstance

/-- Tensoring on the right preserves the initial object, since it is a left adjoint. -/
theorem preservesInitial_tensorRight (X : S) :
    PreservesColimit (Functor.empty.{0} S) (tensorRight X) :=
  have := h.tensorRight_isLeftAdjoint X
  have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    (Adjunction.ofIsLeftAdjoint (tensorRight X)).leftAdjoint_preservesColimits
  inferInstance

end IsMonoidalModelCategory

namespace EnrichedModel

attribute [local instance] IsMonoidalModelCategory.monoidalModelPushoutProduct
  IsMonoidalModelCategory.isCofibrant_unit' IsMonoidalModelCategory.preservesInitial_tensorLeft
  IsMonoidalModelCategory.preservesInitial_tensorRight

variable {S : Type u} [Category.{v} S] [MonoidalCategory S] [ModelCategory S]
  [IsMonoidalModelCategory S]
  {C : Type u₁} [Category.{v₁} C] [ModelCategory C] [EnrichedOrdinaryCategory S C]
  {D : Type u₂} [Category.{v₂} D] [ModelCategory D] [EnrichedOrdinaryCategory S D]
  {F : C ⥤ D} {G : EnrichedFunctor S D C} {adj : F ⊣ enrichedUnderlying G}

local notation "hS" => DerivedMonoidalLocalization.homotopyBase S

/-- **HTT Proposition A.3.1.10**, condition (2) in the sense of Definition A.3.2.1 for the
derived homotopy category of an arbitrary monoidal model category `S` (Hub #3356), and with the
comparison map `F (K ⊗ X) ⟶ K ⊗ F X` of Hub #2938. Let `F ⊣ G` be a Quillen adjunction between
`S`-enriched model categories whose right adjoint is an `S`-enriched functor. Suppose that every
object of `C` is cofibrant and that the comparison maps are weak equivalences for all cofibrant
`X` and `K`. Then `(F, G)` is a Quillen equivalence if and only if `G` restricts to a weak
equivalence of `S`-enriched categories `D° ⥤ C°`. -/
theorem quillenEquivalence_iff_isEnrichedWeakEquivalence_derived
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    q.leftDerived.IsEquivalence ↔
      IsEnrichedWeakEquivalence hS (weakEquivalences S) (q.bifibrantRestriction allCofibrant) :=
  leftDerived_isEquivalence_iff_isEnrichedWeakEquivalence hS hC hD q allCofibrant T T' hβ

/-- **HTT Proposition A.3.1.10**, with condition (2) as an equivalence of `hS`-enriched
categories: the functor `D° ⥤ C°` induced by `G` becomes an enriched equivalence, with an
enriched quasi-inverse and both comparison isomorphisms, after change of enrichment along the
derived right-lax localization `S ⥤ hS`. The hypotheses are those of
`quillenEquivalence_iff_isEnrichedWeakEquivalence_derived`. -/
theorem quillenEquivalence_iff_isEquivalence_derived
    (hC : IsEnrichedModelCategory S C) (hD : IsEnrichedModelCategory S D)
    (q : IsQuillenAdjunction adj) (allCofibrant : ∀ X : C, IsCofibrant X)
    (T : EnrichedTensors S C) (T' : EnrichedTensors S D)
    (hβ : ∀ (X : C) (K : S) [IsCofibrant X] [IsCofibrant K],
      WeakEquivalence (T.tensorMate T' adj X K)) :
    q.leftDerived.IsEquivalence ↔
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (enrichedFunctorTransport hS (q.bifibrantRestriction allCofibrant)) :=
  leftDerived_isEquivalence_iff_isEquivalence hS hC hD q allCofibrant T T' hβ

end EnrichedModel

end HigherToposTheory
