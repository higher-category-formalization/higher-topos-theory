module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import LeanFormalizations.Quasicategories.EnrichedEquivalence
public import LeanFormalizations.Quasicategories.EnrichedJoinTransport
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

/-!
# Genuine enriched equivalences after localization

[HTT Definition A.3.2.1, printed p. 857](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=875).
The criterion applies to a supplied lax monoidal structure on the actual
weak-equivalence localization. In particular it applies to the Book's
monoidal localization when weak equivalences are stable under tensoring.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open LeanFormalizations.Quasicategories.EnrichedEquivalence

universe u u' v v' o o'

namespace HigherToposTheory.EnrichedModel

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  {V' : Type u'} [Category.{v'} V'] [MonoidalCategory V']

omit [MonoidalCategory V] [MonoidalCategory V'] in
/-- A map is a weak equivalence exactly when the given localization inverts it. -/
theorem weakEquivalence_iff_localization_map_isIso (L : V ⥤ V')
    [L.IsLocalization (weakEquivalences V)] {X Y : V} (f : X ⟶ Y) :
    WeakEquivalence f ↔ IsIso (L.map f) := by
  refine ⟨fun h ↦ Localization.inverts L _ f ((weakEquivalence_iff f).1 h), fun h ↦ ?_⟩
  let W := weakEquivalences V
  let e := Localization.uniq W.Q L W
  have hmap : IsIso (e.functor.map (W.Q.map f)) :=
    (NatIso.isIso_map_iff (Localization.compUniqFunctor W.Q L W) f).2 h
  exact (weakEquivalence_iff_localization_isIso f).2 (isIso_of_reflects_iso (W.Q.map f) e.functor)

/-- An enriched functor transported by the given localization has an enriched
quasi-inverse with both comparison isomorphisms exactly when its original
Hom maps are weak equivalences and its localized objects are covered. -/
theorem localizedEnrichedEquivalence_iff (L : V ⥤ V') [L.IsLocalization (weakEquivalences V)]
    [L.LaxMonoidal] {C : Type o} {D : Type o'} [EnrichedCategory V C] [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) :
    IsEquivalence (enrichedFunctorTransport L F) ↔
      (∀ x y, WeakEquivalence (F.map x y)) ∧ (enrichedFunctorTransport L F).forget.EssSurj := by
  rw [isEquivalence_iff]
  exact and_congr
    (forall_congr' fun x ↦ forall_congr' fun y ↦ (weakEquivalence_iff_localization_map_isIso L
      (F.map x y)).symm) Iff.rfl

/-- The mounted enriched weak-equivalence class is exactly the class of functors
that become genuine enriched equivalences in the original homotopy enrichment. -/
theorem enrichedWeakEquivalences_iff_localizedEnrichedEquivalence
    [(weakEquivalences V).IsMonoidal] :
    letI := enrichedCategory.{o, v, u} V
    ∀ {C D : EnrichedCat.{v, u, o} V} (F : C ⟶ D),
      enrichedWeakEquivalences V F ↔ IsEquivalence (transport (homotopyBase V) F) := by
  let := enrichedCategory.{o, v, u} V
  intro C D F
  exact (localizedEnrichedEquivalence_iff (homotopyBase V) F).symm

end HigherToposTheory.EnrichedModel
