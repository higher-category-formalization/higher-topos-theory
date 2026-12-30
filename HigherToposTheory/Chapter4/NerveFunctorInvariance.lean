module

public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence

/-!
# Full faithfulness and essential surjectivity along the nerves

[HTT Remark 1.2.10.2, printed p. 43](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=61)
(April 9, 2017) notes that the two conditions of Definition 1.2.10.1 depend only on homotopy
categories. They therefore survive equivalences, and they survive each passage between the
three models: topological categories, simplicial categories and simplicial sets. For a
simplicial set S the conditions are defined on its coherent realization C[S]. The Book already
proves the other passages. Singular complexes of hom spaces are handled in
`HigherToposTheory.Chapter1.GeometricEnrichedComparison` for full faithfulness and in
`HigherToposTheory.Chapter1.SingularOrdinaryComparison` for essential surjectivity. Geometric
realization of hom objects is handled in `HigherToposTheory.Chapter1.GeometricEnrichedComparison`,
and the passage from S to the topological category |C[S]| in
`HigherToposTheory.Chapter2.TopologicalNerveCounit`. This module adds the two nerve passages, at
the common-universe scope described below.

* From a simplicial category C whose hom objects are Kan complexes to its coherent nerve N(C).
* From a topological category C to its topological nerve N(C).

For the nerves the argument is the following. A functor `F : C ⟶ D` and its nerve are related by
the naturality square of the counit, `C[N(F)] ≫ ε_D = ε_C ≫ F`, with |C[N(F)]| in place of
C[N(F)] for topological categories. Both counits are equivalences
(Theorem 2.2.0.1 for simplicial categories, Theorem 1.1.5.13 for topological categories), and
composing with an equivalence on either side neither creates nor destroys either condition.

The coherent counit also gives the last step of HTT's proof of
[Theorem 2.2.5.1, printed p. 89](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=107).
Let S be a simplicial set and C a locally Kan simplicial category. Under the adjunction, the
categorical equivalences S ⟶ N(C) correspond exactly to the equivalences C[S] ⟶ C of
simplicial categories, because the adjoint of `u : S ⟶ N(C)` is C[u] followed by the counit.

## Scope

The nerve statements are proved at the common-universe scope: objects and hom simplices or
points lie in one universe u, the only case in which the adjunction counits exist.
`coherentRealizationAdjunction` and `topologicalCoherentRealizationAdjunction` keep objects and
hom simplices or points of C[S] in the universe of S, so the statements are made for
`SmallSimplicialCategory.{u}` and `TopologicalCategory.{u, u}`. For categories whose objects lie
in another universe than their homs see `HigherToposTheory.Chapter4.MixedNerveInvariance`, which
uses the statements below. The counit theorems rest on Proposition 2.2.4.1, which the Book proves
by a route that is not HTT's (see `HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence`).

The coherent nerve statements assume Kan hom objects. This is the scope at which HTT compares
the models through N: Theorem 2.2.0.1 assumes fibrant simplicial categories, those with Kan hom
objects, and N is the right Quillen functor of the Quillen equivalence of Theorem 2.2.5.1, whose
derived functor is computed on fibrant objects. A simplicial category C without Kan hom objects
still reaches a nerve, through its realization |C|. The map C ⟶ Sing |C| is an equivalence, the
hom objects of Sing |C| are Kan complexes, and the topological nerve of |C| is the coherent nerve
of Sing |C|. So `SimplicialFunctor.cgRealizationEnrichedFunctor_iff` followed by the topological
nerve statements applies to every functor of `SmallSimplicialCategory.{u}`.

## Main statements

* `SimplicialFunctor.isFullyFaithful_iff_coherentNerve`,
  `SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve` and
  `SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve`: the coherent nerve.
* `TopologicalCategory.isFullyFaithful_iff_topologicalNerve`,
  `TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve` and
  `TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve`: the topological nerve.
* `SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct`: the adjoint criterion.
-/

public section

open CategoryTheory EnrichedCategory SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The coherent nerve -/

section Simplicial

variable {C D : SmallSimplicialCategory.{u}}

/-- The counit square of the coherent nerve adjunction, as a composite of enriched functors. -/
private theorem coherentNerveCounit_comp (F : C ⟶ D) :
    (coherentRealization.map (simplicialNerveFunctor.map F)).comp SSet.{u}
        (coherentRealizationAdjunction.counit.app D) =
      (coherentRealizationAdjunction.counit.app C).comp SSet.{u} F :=
  coherentRealizationAdjunction.counit.naturality F

variable [∀ a b : C, (a ⟶[SSet.{u}] b).KanComplex] [∀ a b : D, (a ⟶[SSet.{u}] b).KanComplex]

/-- Both conditions for the functor C[N(F)] and for `F`, through the two counits. -/
private theorem coherentNerve_iff (F : C ⟶ D) :
    (SimplicialFunctor.IsFullyFaithful (coherentRealization.map (simplicialNerveFunctor.map F)) ↔
        SimplicialFunctor.IsFullyFaithful F) ∧
      (SimplicialFunctor.IsEssentiallySurjective
          (coherentRealization.map (simplicialNerveFunctor.map F)) ↔
        SimplicialFunctor.IsEssentiallySurjective F) := by
  have post := SimplicialFunctor.postcomp_geometricEquivalence_iff
    (coherentRealization.map (simplicialNerveFunctor.map F))
    (coherentRealizationAdjunction.counit.app D) (coherentNerveCounit_isGeometricEquivalence D)
  have pre := SimplicialFunctor.precomp_geometricEquivalence_iff
    (coherentRealizationAdjunction.counit.app C) F (coherentNerveCounit_isGeometricEquivalence C)
  rw [coherentNerveCounit_comp] at post
  exact ⟨post.1.symm.trans pre.1, post.2.symm.trans pre.2⟩

/-- **HTT Remark 1.2.10.2** for the coherent nerve. Let `F` be a simplicial functor between
simplicial categories whose hom objects are Kan complexes. Then `F` is fully faithful exactly
when the map of coherent nerves N(F) is. -/
theorem SimplicialFunctor.isFullyFaithful_iff_coherentNerve (F : C ⟶ D) :
    SimplicialFunctor.IsFullyFaithful F ↔
      SimplicialMap.IsFullyFaithful (simplicialNerveFunctor.map F) :=
  (coherentNerve_iff F).1.symm

/-- **HTT Remark 1.2.10.2** for the coherent nerve. Let `F` be a simplicial functor between
simplicial categories whose hom objects are Kan complexes. Then `F` is essentially surjective
exactly when the map of coherent nerves N(F) is. -/
theorem SimplicialFunctor.isEssentiallySurjective_iff_coherentNerve (F : C ⟶ D) :
    SimplicialFunctor.IsEssentiallySurjective F ↔
      SimplicialMap.IsEssentiallySurjective (simplicialNerveFunctor.map F) :=
  (coherentNerve_iff F).2.symm.trans (SimplicialMap.isEssentiallySurjective_iff _).symm

/-- Let `F` be a simplicial functor between simplicial categories whose hom objects are Kan
complexes. Then `F` is an equivalence of simplicial categories (Definition 1.1.4.4) exactly
when N(F) is a categorical equivalence (Definition 1.1.5.14). -/
theorem SimplicialFunctor.isGeometricEquivalence_iff_coherentNerve (F : C ⟶ D) :
    SimplicialFunctor.IsGeometricEquivalence F ↔
      SimplicialMap.IsCategoricalEquivalence (simplicialNerveFunctor.map F) := by
  rw [SimplicialMap.isCategoricalEquivalence_iff_simplicial,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
  exact and_congr (coherentNerve_iff F).1.symm (coherentNerve_iff F).2.symm

/-- The last step of the proof of **HTT Theorem 2.2.5.1**. Let `C` be a simplicial category
whose hom objects are Kan complexes and `S` a simplicial set. Under the adjunction, the
categorical equivalences S ⟶ N(C) correspond exactly to the equivalences of simplicial
categories C[S] ⟶ C. -/
theorem SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct {S : SSet.{u}}
    (u : S ⟶ simplicialNerveFunctor.obj C) :
    SimplicialMap.IsCategoricalEquivalence u ↔
      SimplicialFunctor.IsGeometricEquivalence
        ((coherentRealizationAdjunction.homEquiv S C).symm u) := by
  have post := SimplicialFunctor.postcomp_geometricEquivalence_iff (coherentRealization.map u)
    (coherentRealizationAdjunction.counit.app C) (coherentNerveCounit_isGeometricEquivalence C)
  rw [SimplicialMap.isCategoricalEquivalence_iff_simplicial, Adjunction.homEquiv_counit,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff,
    SimplicialFunctor.IsGeometricEquivalence, SimplicialFunctor.isGeometricEquivalence_iff]
  exact and_congr post.1.symm post.2.symm

end Simplicial

/-! ### The topological nerve -/

section Topological

variable {C D : TopologicalCategory.{u, u}}

/-- The counit square of the topological nerve adjunction, as a composite of enriched
functors. -/
private theorem topologicalNerveCounit_comp (F : C ⟶ D) :
    (topologicalCoherentRealization.map (topologicalNerveFunctor.map F)).comp
        CompactlyGeneratedWeakHausdorff.{u}
        (topologicalCoherentRealizationAdjunction.counit.app D) =
      (topologicalCoherentRealizationAdjunction.counit.app C).comp
        CompactlyGeneratedWeakHausdorff.{u} F :=
  topologicalCoherentRealizationAdjunction.counit.naturality F

/-- Both conditions for the functor |C[N(F)]| and for `F`, through the two counits. -/
private theorem topologicalNerve_iff (F : C ⟶ D) :
    (TopologicalCategory.IsFullyFaithful
          (topologicalCoherentRealization.map (topologicalNerveFunctor.map F)) ↔
        TopologicalCategory.IsFullyFaithful F) ∧
      (TopologicalCategory.IsEssentiallySurjective
          (topologicalCoherentRealization.map (topologicalNerveFunctor.map F)) ↔
        TopologicalCategory.IsEssentiallySurjective F) := by
  have post := TopologicalCategory.postcomp_geometricEquivalence_iff
    (topologicalCoherentRealization.map (topologicalNerveFunctor.map F))
    (topologicalCoherentRealizationAdjunction.counit.app D)
    (topologicalCoherentRealizationCounit_isGeometricEquivalence D)
  have pre := TopologicalCategory.precomp_geometricEquivalence_iff
    (topologicalCoherentRealizationAdjunction.counit.app C) F
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
  rw [topologicalNerveCounit_comp] at post
  exact ⟨post.1.symm.trans pre.1, post.2.symm.trans pre.2⟩

/-- **HTT Remark 1.2.10.2** for the topological nerve. A functor `F` of topological categories is
fully faithful exactly when the map of topological nerves N(F) is. -/
theorem TopologicalCategory.isFullyFaithful_iff_topologicalNerve (F : C ⟶ D) :
    TopologicalCategory.IsFullyFaithful F ↔
      SimplicialMap.IsFullyFaithful (topologicalNerveFunctor.map F) :=
  (topologicalNerve_iff F).1.symm.trans (SimplicialMap.isFullyFaithful_iff_topological _).symm

/-- **HTT Remark 1.2.10.2** for the topological nerve. A functor `F` of topological categories is
essentially surjective exactly when the map of topological nerves N(F) is. -/
theorem TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve (F : C ⟶ D) :
    TopologicalCategory.IsEssentiallySurjective F ↔
      SimplicialMap.IsEssentiallySurjective (topologicalNerveFunctor.map F) :=
  (topologicalNerve_iff F).2.symm.trans
    (SimplicialMap.isEssentiallySurjective_iff_topological _).symm

/-- A functor `F` of topological categories is an equivalence in the sense of Definition 1.1.3.6
exactly when N(F) is a categorical equivalence (Definition 1.1.5.14). -/
theorem TopologicalCategory.isGeometricEquivalence_iff_topologicalNerve (F : C ⟶ D) :
    EnrichedEquivalence.IsEquivalence (geometricHomotopyFunctor F) ↔
      SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map F) := by
  rw [SimplicialMap.IsCategoricalEquivalence, SimplicialMap.homotopyEnrichedFunctor,
    SimplicialMap.isGeometricEquivalence_iff, TopologicalCategory.isGeometricEquivalence_iff]
  exact and_congr (TopologicalCategory.isFullyFaithful_iff_topologicalNerve F)
    (TopologicalCategory.isEssentiallySurjective_iff_topologicalNerve F)

end Topological

end

end HigherToposTheory
