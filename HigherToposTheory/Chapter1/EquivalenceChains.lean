module

public import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
public import HigherToposTheory.Chapter1.TopologicalEquivalences

/-!
# Equivalent topological categories

[HTT §1.1.3, printed p. 17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=35), April 2017,
calls two topological categories equivalent when they are joined by a chain of equivalences
(Definition 1.1.3.6). We state this relation as `TopologicalCategory.AreEquivalent`, together with
the analogous relations for simplicial categories (Definition 1.1.4.4) and for simplicial sets with
categorical equivalences (Definition 1.1.5.14).

By definition, a functor `F : C ⟶ D` of topological categories is an equivalence exactly when
hF : hC ⟶ hD is an equivalence of H-enriched categories. As equivalences of enriched categories can
be reversed and composed, equivalent topological categories have equivalent H-enriched homotopy
categories (`TopologicalCategory.AreEquivalent.homotopyEnrichment`). So hC is an invariant of `C`,
as [Remark 1.1.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=36) says. The converse
fails, see `HigherToposTheory.Chapter4.HomotopyCategoryCounterexample`.

Geometric realization of hom objects takes chains of equivalences of simplicial categories to chains
of equivalences of topological categories, and coherent realization takes chains of categorical
equivalences to chains of equivalences of simplicial categories.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories

universe u v

namespace HigherToposTheory

local notation "V" => CompactlyGeneratedWeakHausdorff
local notation "H" => GeometricHomotopyCategory

/-! ### Equivalences of enriched categories -/

section Enriched

variable {W : Type*} [Category* W] [MonoidalCategory W] {A B C : Type*}
  [EnrichedCategory W A] [EnrichedCategory W B] [EnrichedCategory W C]

/-- Two enriched categories are equivalent when there is an enriched equivalence between them. -/
@[expose] def AreEnrichedEquivalent (W : Type*) [Category* W] [MonoidalCategory W] (A B : Type*)
    [EnrichedCategory W A] [EnrichedCategory W B] : Prop :=
  ∃ F : EnrichedFunctor W A B, EnrichedEquivalence.IsEquivalence F

theorem AreEnrichedEquivalent.refl (A : Type*) [EnrichedCategory W A] :
    AreEnrichedEquivalent W A A :=
  ⟨_, GeometricFunctorInvariance.isEquivalence_id A⟩

theorem AreEnrichedEquivalent.symm (h : AreEnrichedEquivalent W A B) :
    AreEnrichedEquivalent W B A := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, ⟨a⟩, ⟨b⟩⟩ := id hF
  refine ⟨G, GeometricFunctorInvariance.isEquivalence_of_comp_right G F hF
    ((EnrichedEquivalence.isEquivalence_iff _).2
      ⟨b.fullyFaithful, ⟨fun x ↦ ⟨x, ⟨(b.app x).symm⟩⟩⟩⟩)⟩

theorem AreEnrichedEquivalent.trans (h : AreEnrichedEquivalent W A B)
    (h' : AreEnrichedEquivalent W B C) : AreEnrichedEquivalent W A C := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  have := GeometricFunctorInvariance.precomp_iff F G hF
  obtain ⟨ff, es⟩ := (EnrichedEquivalence.isEquivalence_iff G).1 hG
  exact ⟨F.comp W G, (EnrichedEquivalence.isEquivalence_iff _).2 ⟨this.1.2 ff, this.2.2 es⟩⟩

end Enriched

/-! ### Equivalent topological categories, simplicial categories and simplicial sets -/

/-- Two topological categories are equivalent when a chain of equivalences joins them
(HTT §1.1.3, printed p. 17). -/
@[expose] def TopologicalCategory.AreEquivalent : (C D : TopologicalCategory.{u, v}) → Prop :=
  Relation.EqvGen fun C D ↦ ∃ F : EnrichedFunctor V C D, IsGeometricEquivalence F

/-- Two simplicial categories are equivalent when a chain of equivalences joins them. -/
@[expose] def SimplicialFunctor.AreEquivalent : (C D : SmallSimplicialCategory.{u}) → Prop :=
  Relation.EqvGen fun C D ↦ ∃ F : EnrichedFunctor SSet.{u} C D, IsGeometricEquivalence F

/-- Two simplicial sets are equivalent when a chain of categorical equivalences joins them. -/
@[expose] def SimplicialMap.AreEquivalent : (X Y : SSet.{u}) → Prop :=
  Relation.EqvGen fun X Y ↦ ∃ f : X ⟶ Y, IsCategoricalEquivalence f

/-- **HTT Remark 1.1.3.8**: the H-enriched homotopy category is an invariant of a topological
category. Equivalent topological categories have equivalent H-enriched homotopy categories. -/
theorem TopologicalCategory.AreEquivalent.homotopyEnrichment {C D : TopologicalCategory.{u, v}}
    (h : AreEquivalent C D) :
    AreEnrichedEquivalent H (geometricHomotopyEnrichment C) (geometricHomotopyEnrichment D) := by
  induction h with
  | rel C D h =>
    obtain ⟨F, hF⟩ := h
    exact ⟨_, hF⟩
  | refl C => exact .refl _
  | symm C D _ ih => exact ih.symm
  | trans C D E _ _ ih ih' => exact ih.trans ih'

/-- Geometric realization of hom objects preserves chains of equivalences. -/
theorem SimplicialFunctor.AreEquivalent.realization {C D : SmallSimplicialCategory.{u}}
    (h : AreEquivalent C D) :
    TopologicalCategory.AreEquivalent (cgRealizationEnrichment C) (cgRealizationEnrichment D) := by
  induction h with
  | rel C D h =>
    obtain ⟨F, hF⟩ := h
    exact .rel _ _ ⟨_, (isGeometricEquivalence_iff_realization F).1 hF⟩
  | refl C => exact .refl _
  | symm C D _ ih => exact ih.symm
  | trans C D E _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Coherent realization preserves chains of equivalences. -/
theorem SimplicialMap.AreEquivalent.coherentRealization {X Y : SSet.{u}} (h : AreEquivalent X Y) :
    SimplicialFunctor.AreEquivalent (coherentRealization.obj X) (coherentRealization.obj Y) := by
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    exact .rel _ _ ⟨_, hf⟩
  | refl C => exact .refl _
  | symm C D _ ih => exact ih.symm
  | trans C D E _ _ ih ih' => exact ih.trans _ _ _ ih'

end HigherToposTheory
