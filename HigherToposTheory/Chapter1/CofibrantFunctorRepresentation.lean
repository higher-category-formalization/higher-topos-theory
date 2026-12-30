module

public import HigherToposTheory.Chapter1.TopologicalIntervalResolution
public import HigherToposTheory.Chapter1.TopologicalMappingPathCategory
public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter2.JoyalBergnerComparison
public import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
public import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
public import HigherToposTheory.Chapter4.NerveFunctorInvariance

/-!
# Topological functors representing ∞-categorical functors

[HTT Remark 1.2.7.1, printed p. 39](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=57)
(April 9, 2017) says that for a cofibrant topological category C, for example C = |C[S]| for a
simplicial set S, the topological functors C ⟶ C' contain representatives for every
∞-categorical functor from C to C'. The other assertions of the remark are formalized in
`HigherToposTheory.Chapter1.TopologicalIntervalResolution` and
`HigherToposTheory.Chapter1.WalkingArrowProductNoncofibrancy`.

We read an ∞-categorical functor from C to C' as a map of simplicial sets
N(C) ⟶ N(C') of topological nerves (Definition 1.1.5.5). A topological functor F represents
g when N(F) and g are homotopic, that is, equivalent as objects of the ∞-category
Fun(N(C), N(C')) (`AreHomotopic`, HTT §2.2.5). `TopologicalCategory.RepresentsFunctors C` says
that every map N(C) ⟶ N(C') into the nerve of every topological category C' is represented.

`TopologicalCategory.IsCofibrantObject C` is the left lifting property of the functor from the empty
topological category against the trivial fibrations `topologicalTrivialFibrations`: functors that
are surjective on objects and whose hom maps become trivial Kan fibrations after taking singular
complexes. Everything is stated in `TopologicalCategory.{u, u}` for an arbitrary universe `u`. In
`TopologicalCategory.{0, 0}` the trivial fibrations are the right lifting class of the generating
cofibrations `{∅ ⟶ *, [1](|∂Δ[n]|) ⟶ [1](|Δ[n]|)}` (`quillenTrivialFibrations_eq_rlp`), so
cofibrancy agrees with the generator form of `TopologicalIntervalResolution`
(`isCofibrantObject_iff_generators`).

## Main statements

* `TopologicalCategory.representsFunctors_of_cofibrant`: the remark. Every cofibrant
  topological category represents all functors.
* `TopologicalCategory.topologicalCoherentRealization_cofibrant`: the example. For every
  simplicial set S, the topological category |C[S]| is cofibrant. A trivial fibration of
  topological categories becomes a trivial fibration of simplicial sets after taking topological
  nerves (`JoyalBergner.nerve_rlp_monomorphisms`), and one lifts along the adjunction.
* `TopologicalCategory.representsFunctors_topologicalCoherentRealization`: for every simplicial
  set S, in every universe, |C[S]| represents all functors. The representing functor of g is the
  adjunct of the restriction of g along the unit S ⟶ N|C[S]|. The unit is a categorical
  equivalence (the paragraph after Remark 1.1.5.17,
  `topologicalCoherentRealizationUnit_isCategoricalEquivalence`), so precomposition with it
  reflects homotopy of maps into the quasicategory N(C') (Corollary 1.1.5.12 and
  Proposition 2.2.5.8).

## Proof of the general clause

Let C be cofibrant and let ε : |C[N(C)]| ⟶ C be the counit. It is surjective on objects and a
weak equivalence of topological categories
(`topologicalCoherentRealizationCounit_isGeometricEquivalence`). Factor it through its
mapping-path category P(ε) (`HigherToposTheory.Chapter1.TopologicalMappingPathCategory`): the
end-point functor P(ε) ⟶ C is a trivial fibration, so C is a retract of P(ε)
(`RepresentsFunctors.of_retract`). The constant-path inclusion |C[N(C)]| ⟶ P(ε) has a retraction
and is a weak equivalence, so its nerve is a categorical equivalence, and P(ε) inherits
representation from |C[N(C)]| (`RepresentsFunctors.of_section`).

## Universes

All statements are universe-polymorphic, with C and C' in a common universe `u`, and cofibrancy
(`IsCofibrantObject`) is taken in `u`. The remark puts no size condition on C or C', so it also
covers a small cofibrant C with a large target C'. That case is proved in
`HigherToposTheory.Chapter1.TopologicalCategoryUniverseLift`
(`representsFunctors_universeLift_of_cofibrant`), via the universe lift
`TopologicalCategory.universeLift` and the identification of the lift of |C[S]| with
|C[ULift S]|.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Precomposition with a categorical equivalence reflects homotopy of maps into an
∞-category. -/
theorem SimplicialMap.IsCategoricalEquivalence.areHomotopic_of_comp {K L C : SSet.{u}}
    [C.Quasicategory] {w : K ⟶ L} (hw : IsCategoricalEquivalence w) {f g : L ⟶ C}
    (h : AreHomotopic (w ≫ f) (w ≫ g)) : AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq] at h ⊢
  apply (hw.categoricalEquivalences C).injective
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
  exact h

namespace TopologicalCategory

open IntervalResolution

/-- A topological category `C` represents all ∞-categorical functors (HTT Remark 1.2.7.1) if
for every topological category `D`, every map of topological nerves N(C) ⟶ N(D) is homotopic,
as an object of Fun(N(C), N(D)), to the nerve of a topological functor C ⟶ D. -/
@[expose]
def RepresentsFunctors (C : TopologicalCategory.{u, u}) : Prop :=
  ∀ (D : TopologicalCategory.{u, u})
    (g : topologicalNerveFunctor.obj C ⟶ topologicalNerveFunctor.obj D),
    ∃ F : C ⟶ D, AreHomotopic (topologicalNerveFunctor.map F) g

/-- **HTT Remark 1.2.7.1**, the example C = |C[S]|. For every simplicial set `S` and every
topological category `D`, every map N|C[S]| ⟶ N(D) of topological nerves is homotopic to the
nerve of a topological functor |C[S]| ⟶ D. -/
theorem representsFunctors_topologicalCoherentRealization (S : SSet.{u}) :
    RepresentsFunctors (topologicalCoherentRealization.obj S) := by
  intro D g
  let adj := topologicalCoherentRealizationAdjunction.{u}
  let η : S ⟶ topologicalNerveFunctor.obj (topologicalCoherentRealization.obj S) := adj.unit.app S
  let F := (adj.homEquiv S D).symm (η ≫ g)
  have hq : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  refine ⟨F,
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence S).areHomotopic_of_comp ?_⟩
  have hF : η ≫ topologicalNerveFunctor.map F = η ≫ g := by
    rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]
  rw [hF]
  exact AreHomotopic.refl _

/-- A retract of a topological category that represents all functors represents all
functors. -/
theorem RepresentsFunctors.of_retract {C P : TopologicalCategory.{u, u}}
    (hP : RepresentsFunctors P) (s : C ⟶ P) (p : P ⟶ C) (hsp : s ≫ p = 𝟙 C) :
    RepresentsFunctors C := by
  intro D g
  obtain ⟨G, hG⟩ := hP D (topologicalNerveFunctor.map p ≫ g)
  refine ⟨s ≫ G, ?_⟩
  have h := hG.comp_left (topologicalNerveFunctor.map s)
  have e : topologicalNerveFunctor.map s ≫ topologicalNerveFunctor.map p ≫ g = g := by
    rw [← Category.assoc, ← Functor.map_comp, hsp, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [e] at h
  rw [Functor.map_comp]
  exact h


/-- A topological category `C` is cofibrant if every functor `C ⟶ Y` lifts along every trivial
fibration `X ⟶ Y` (`topologicalTrivialFibrations`: surjective on objects, with hom maps that
become trivial Kan fibrations after taking singular complexes). This is the left lifting property
of the functor from the empty topological category against the trivial fibrations, stated in
every universe. In `TopologicalCategory.{0, 0}` the trivial fibrations are the right lifting class
of the generating cofibrations `{∅ ⟶ *, [1](|∂Δ[n]|) ⟶ [1](|Δ[n]|)}`, and cofibrancy agrees with
the generator form used in `TopologicalIntervalResolution` (`isCofibrantObject_iff_generators`). -/
@[expose]
def IsCofibrantObject (C : TopologicalCategory.{u, u}) : Prop :=
  ∀ {X Y : TopologicalCategory.{u, u}} (F : X ⟶ Y), topologicalTrivialFibrations F →
    ∀ g : C ⟶ Y, ∃ l : C ⟶ X, l ≫ F = g

/-- In `TopologicalCategory.{0, 0}`, cofibrancy is the left lifting property of the functor from
the empty topological category against the right lifting class of the generating cofibrations. -/
theorem isCofibrantObject_iff_generators (C : TopologicalCategory.{0, 0}) :
    IsCofibrantObject C ↔ ∀ {X Y : TopologicalCategory.{0, 0}} (F : X ⟶ Y),
      topologicalCofibrationGenerators.rlp F →
        HasLiftingProperty (emptyCategoryIsInitial.to C) F := by
  change ObjectLLP quillenTrivialFibrations C ↔ _
  rw [objectLLP_iff_initial emptyCategoryIsInitial, quillenTrivialFibrations_eq_rlp]

/-- The cofibrancy step of HTT Remark 1.2.7.1. If `C` is cofibrant, `p : P ⟶ C` is a trivial
fibration and `P` represents all functors, then so does `C`: `C` is a retract of `P`. -/
theorem representsFunctors_of_cofibrant_of_trivialFibration {C P : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C) (p : P ⟶ C) (hp : topologicalTrivialFibrations p)
    (hP : RepresentsFunctors P) : RepresentsFunctors C := by
  obtain ⟨s, hs⟩ := hC p hp (𝟙 C)
  exact hP.of_retract s p hs

/-- Let `i : A ⟶ P` be a functor with a retraction `r`, such that N(i) is a categorical
equivalence. If `A` represents all functors, then so does `P`. -/
theorem RepresentsFunctors.of_section {A P : TopologicalCategory.{u, u}}
    (hA : RepresentsFunctors A) (i : A ⟶ P) (r : P ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hi : SimplicialMap.IsCategoricalEquivalence (topologicalNerveFunctor.map i)) :
    RepresentsFunctors P := by
  intro D g
  obtain ⟨G, hG⟩ := hA D (topologicalNerveFunctor.map i ≫ g)
  have hq : (topologicalNerveFunctor.obj D).Quasicategory := topologicalNerve_quasicategory D
  refine ⟨r ≫ G, hi.areHomotopic_of_comp ?_⟩
  rw [← Functor.map_comp, ← Category.assoc, hir, Category.id_comp]
  exact hG

/-- Let `ε : A ⟶ C` be a weak equivalence of topological categories (HTT Definition 1.1.3.6)
that is surjective on objects, with `A` representing all functors. If `C` is cofibrant, then `C`
represents all functors. The trivial fibration onto `C` is the end-point evaluation of the
mapping-path category P(ε), and `A` is a retract of P(ε) through a weak equivalence. -/
theorem representsFunctors_of_cofibrant_of_isGeometricEquivalence
    {A C : TopologicalCategory.{u, u}} (hC : IsCofibrantObject C)
    (ε : A ⟶ C) (hε : IsGeometricEquivalence ε) (hobj : Function.Surjective ε.obj)
    (hA : RepresentsFunctors A) : RepresentsFunctors C := by
  have hmap := ((isGeometricEquivalence_iff_weakHomotopyEquivalence ε).1 hε).1
  have hP : RepresentsFunctors (pathCategory ε) :=
    hA.of_section (pathIncl ε) (pathRetract ε) (pathIncl_comp_pathRetract ε)
      ((isGeometricEquivalence_iff_topologicalNerve _).1 (pathIncl_isGeometricEquivalence ε))
  exact representsFunctors_of_cofibrant_of_trivialFibration hC (pathEnd ε)
    (pathEnd_mem_topologicalTrivialFibrations ε hobj hmap) hP

section CoherentRealizationCofibrant

open Limits MorphismProperty HomotopicalAlgebra JoyalBergner

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

/-- The example of HTT Remark 1.2.7.1: for every simplicial set `S`, the topological category
|C[S]| is cofibrant. A trivial fibration of topological categories becomes a trivial fibration of
simplicial sets after taking topological nerves, and functors |C[S]| ⟶ D correspond to maps
S ⟶ N(D). -/
theorem topologicalCoherentRealization_cofibrant (S : SSet.{u}) :
    IsCofibrantObject (topologicalCoherentRealization.obj S) := by
  intro X Y F hF g
  have hB : bergnerGenerators.rlp (cgSingularEnrichmentFunctor.map F) := by
    rw [bergnerGenerators_rlp_iff]
    refine ⟨hF.1, fun x y ↦ ?_⟩
    have h := hF.2 x y
    rw [← cofibrations_rlp, SSet.modelCategoryQuillen.cofibrations_eq] at h
    exact h
  have hN : (monomorphisms SSet.{u}).rlp (topologicalNerveFunctor.map F) :=
    nerve_rlp_monomorphisms _ hB
  let hI : IsInitial ((⊥ : S.Subcomplex) : SSet.{u}) := Subcomplex.isInitialBot
  let adj := topologicalCoherentRealizationAdjunction.{u}
  have hl := hN (⊥ : S.Subcomplex).ι (monomorphisms.infer_property _)
  have sq : CommSq (hI.to _) (⊥ : S.Subcomplex).ι (topologicalNerveFunctor.map F)
      (adj.homEquiv _ _ g) :=
    ⟨hI.hom_ext _ _⟩
  obtain ⟨l⟩ := (hl.sq_hasLift sq).exists_lift
  refine ⟨(adj.homEquiv _ _).symm l.l, ?_⟩
  rw [← adj.homEquiv_naturality_right_symm, l.fac_right, Equiv.symm_apply_apply]

end CoherentRealizationCofibrant

/-- **HTT Remark 1.2.7.1.** Let `C` be a cofibrant topological category, in any universe. Then
for every topological category `D` in the same universe, every map of topological nerves
N(C) ⟶ N(D) is homotopic, as an object of Fun(N(C), N(D)), to the nerve of a topological functor
C ⟶ D. -/
theorem representsFunctors_of_cofibrant {C : TopologicalCategory.{u, u}}
    (hC : IsCofibrantObject C) : RepresentsFunctors C :=
  representsFunctors_of_cofibrant_of_isGeometricEquivalence hC
    (topologicalCoherentRealizationAdjunction.counit.app C)
    (topologicalCoherentRealizationCounit_isGeometricEquivalence C)
    (fun c ↦ ⟨_, (topologicalCoherentRealizationCounit_obj C
      ((topologicalNerveVertexEquiv C).symm c)).trans (Equiv.apply_symm_apply _ c)⟩)
    (representsFunctors_topologicalCoherentRealization _)

end TopologicalCategory

end

end HigherToposTheory
