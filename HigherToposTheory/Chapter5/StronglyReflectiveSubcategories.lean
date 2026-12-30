module

public import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
public import HigherToposTheory.Chapter5.LiteralPresentableSections
public import HigherToposTheory.Chapter5.SmallSetLocalityTransfer
public import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import HigherToposTheory.Chapter6.StronglySaturatedPreimageSmallGeneration
import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories

/-!
# Strongly reflective subcategories (HTT Lemmas 5.5.4.17–5.5.4.19)

[HTT, §5.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=501) (April 9, 2017,
printed pp. 483–484). A full subcategory `C₀` of a presentable ∞-category `C` is *strongly
reflective* if it is presentable, stable under equivalence in `C`, and the inclusion `C₀ ⊆ C` has
a left adjoint. This is the predicate
`PresentableSectionLocalization.IsStronglyReflectiveSubcategory` (the second description on
printed p. 483).

* `isStronglyReflectiveSubcategory_localObjects`: for a small set `S` of morphisms, the `S`-local
  objects form a strongly reflective subcategory (HTT Proposition 5.5.4.15), at an arbitrary
  ambient universe `max (w + 1) a`.
* `IsStronglyReflectiveSubcategory.exists_small_isLocal`: conversely, every strongly reflective
  subcategory is the subcategory of `S`-local objects for a small set `S` (printed p. 483,
  "According to Proposition 5.5.4.15 …"). This restates, in terms of `localObjects`, the
  implication (2) → (4) of
  `LiteralPresentableSections.isAccessibleLocalization_tfae_of_presentable`.
* **HTT Lemma 5.5.4.17** (`IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint`): for an
  adjunction `f ⊣ f*` between presentable ∞-categories and a strongly reflective `C₀ ⊆ C`, the
  objects `D` with `f* D ∈ C₀` form a strongly reflective subcategory of `D`.
* **HTT Lemma 5.5.4.18** (`IsStronglyReflectiveSubcategory.iInf`): a small intersection of strongly
  reflective subcategories is strongly reflective.
* **HTT Lemma 5.5.4.19** (`isStronglyReflectiveSubcategory_limitConeObjects`): the limit diagrams
  form a strongly reflective subcategory of `Fun(K◁, C)`, for every small simplicial set `K`. The
  presentability of `Fun(K◁, C)` is HTT Proposition 5.5.3.6
  (`IsPresentableQuasicategory.functorQuasicategory`). The case `K = Δ[n]` is
  `isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex`.

Presentability is `IsPresentableQuasicategory`, accessibility in the compact-generation form of
HTT Proposition 5.4.2.2 (3). In Lemma 5.5.4.17 the right adjoint is supplied: its existence is HTT
Corollary 5.5.2.9, which the printed statement uses ("let `f*` denote a right adjoint of `f`").
The converse direction and Lemmas 5.5.4.17–5.5.4.19 are stated for quasicategories in
`SSet.{u + 1}` with smallness universe `u`, the scope of HTT Proposition 5.5.4.16 on `main`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open scoped Simplicial

universe u v w a

namespace HigherToposTheory

noncomputable section

/-- Local objects are stable under equivalence in the homotopy category. -/
theorem isClosedUnderIsomorphisms_localObjects {C : SSet.{v}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ C)) : (localObjects S).IsClosedUnderIsomorphisms where
  of_iso {X Y} i hX := by
    induction X using HomotopyCategory.rec with | mk x =>
    induction Y using HomotopyCategory.rec with | mk y =>
    exact isLocal_of_iso i hX

/-- **HTT Proposition 5.5.4.15, strong reflectivity.** For a small set `S` of morphisms of a
presentable quasicategory, the `S`-local objects form a strongly reflective subcategory. -/
theorem isStronglyReflectiveSubcategory_localObjects {B : SSet.{max (w + 1) a}} [B.Quasicategory]
    (hB : IsPresentableQuasicategory.{w, max (w + 1) a} B)
    (S : Set ((Δ[1] : SSet.{max (w + 1) a}) ⟶ B)) [Small.{w} S] :
    IsStronglyReflectiveSubcategory.{w, max (w + 1) a} (localObjects S) := by
  obtain ⟨-, hD, L, hL, -⟩ := exists_smallSetLocalization (S := S) hB
  exact ⟨⟨L, hL⟩, isClosedUnderIsomorphisms_localObjects S, hD⟩

/-- An object property which agrees with the local objects of a small set is strongly
reflective. -/
theorem isStronglyReflectiveSubcategory_of_eq_localObjects {B : SSet.{max (w + 1) a}}
    [B.Quasicategory] (hB : IsPresentableQuasicategory.{w, max (w + 1) a} B)
    {P : ObjectProperty B.HomotopyCategory} {S : Set ((Δ[1] : SSet.{max (w + 1) a}) ⟶ B)}
    (hS : Small.{w} S) (hP : P = localObjects S) :
    IsStronglyReflectiveSubcategory.{w, max (w + 1) a} P := by
  subst hP
  exact isStronglyReflectiveSubcategory_localObjects hB S

section Converse

variable {C : SSet.{u + 1}} [C.Quasicategory]

/-- **Strongly reflective subcategories are local (HTT §5.5.4, printed p. 483).** Let `C` be a
presentable quasicategory. Every strongly reflective subcategory of `C` is the subcategory of
`S`-local objects for a small set `S` of morphisms of `C`. This is the implication (2) → (4) of
`LiteralPresentableSections.isAccessibleLocalization_tfae_of_presentable`, stated with
`localObjects`. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.exists_small_isLocal
    (hC : IsPresentableQuasicategory.{u, u + 1} C) {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStronglyReflectiveSubcategory.{u, u + 1} P) :
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ C), Small.{u} S ∧ P = localObjects S := by
  obtain ⟨S, hS, hPS⟩ :=
    ((LiteralPresentableSections.isAccessibleLocalization_tfae_of_presentable hC P).out 2 4).1 hP
  refine ⟨S, hS, funext fun X ↦ propext ?_⟩
  induction X using HomotopyCategory.rec with | mk z =>
  exact hPS z

end Converse

/-- **HTT Lemma 5.5.4.17.** Let `f : C ⟶ D` be a functor between presentable quasicategories with
a right adjoint `g`, and let `C₀ ⊆ C` be strongly reflective. Then the full subcategory `D₀ ⊆ D`
of the objects `d` with `g d ∈ C₀` is strongly reflective. If `C₀` consists of the `S`-local
objects, then `D₀` consists of the `f(S)`-local objects. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.inverseImage_rightAdjoint
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (hfg : IsQuasicategoryLeftAdjoint f g) {P : ObjectProperty C.HomotopyCategory}
    (hP : IsStronglyReflectiveSubcategory.{u, u + 1} P) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (P.inverseImage (mapHomotopyCategory g)) := by
  obtain ⟨S, hS, rfl⟩ := hP.exists_small_isLocal hC
  refine isStronglyReflectiveSubcategory_of_eq_localObjects.{u, u} hD
    (SmallSetLocality.small_postcomp_image.{u + 1, u} f S) (funext fun X ↦ propext ?_)
  induction X using HomotopyCategory.rec with | mk d =>
  exact SmallSetLocality.isLocal_rightAdjoint_iff hfg S d

/-- **HTT Lemma 5.5.4.18.** Let `C` be a presentable quasicategory and let `P i` be a small family
of strongly reflective subcategories of `C`. Then their intersection is strongly reflective. If
each `P i` consists of the `S i`-local objects, the intersection consists of the
`⋃ i, S i`-local objects. -/
theorem PresentableSectionLocalization.IsStronglyReflectiveSubcategory.iInf
    {C : SSet.{u + 1}}
    (hC : IsPresentableQuasicategory.{u, u + 1} C) {I : Type v} [Small.{u} I]
    (P : I → ObjectProperty C.HomotopyCategory)
    (hP : ∀ i, IsStronglyReflectiveSubcategory.{u, u + 1} (P i)) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (fun x ↦ ∀ i, P i x) := by
  obtain ⟨-, κ, hκ⟩ := hC.1
  let : C.Quasicategory := hκ.1.quasicategory
  obtain ⟨S, hS, h⟩ := SmallSetLocality.exists_small_local_set_iInf.{u + 1, v, u} P
    fun i ↦ (hP i).exists_small_isLocal hC
  exact isStronglyReflectiveSubcategory_of_eq_localObjects.{u, u} hC hS h

/-- **HTT Lemma 5.5.4.19.** Let `C` be a presentable quasicategory and `K` a small simplicial set.
The limit diagrams `K◁ ⟶ C` form a strongly reflective subcategory of `Fun(K◁, C)`. The limit
diagrams are the `S`-local objects for a small set `S`, and `Fun(K◁, C)` is presentable by HTT
Proposition 5.5.3.6, so HTT Proposition 5.5.4.15 applies. -/
theorem isStronglyReflectiveSubcategory_limitConeObjects {K C : SSet.{u + 1}}
    [hK : FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (limitConeObjects K C) := by
  let := functorSimplicialSet_quasicategory (simplicialJoin (Δ[0] : SSet.{u + 1}) K) C
  have : FunctorToTypes.Small.{u} (simplicialJoin (Δ[0] : SSet.{u + 1}) K) :=
    smallJoin (smallStdSimplex 0) hK
  have hFun := hC.functorQuasicategory (K := simplicialJoin (Δ[0] : SSet.{u + 1}) K)
  obtain ⟨-, κ, hκ⟩ := hC.1
  obtain ⟨S, hS, h⟩ := SmallSetLocality.limitConeObjects_eq_isLocal.{u + 1, u} (K := K) hC.2
    (SmallSetLocality.HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory hκ)
  exact isStronglyReflectiveSubcategory_of_eq_localObjects.{u, u} hFun hS h

/-- **HTT Lemma 5.5.4.19 for `K = Δ[n]`.** For a presentable quasicategory `C`, the limit diagrams
`Δ⁰ ⋆ Δ[n] ⟶ C` form a strongly reflective subcategory of `Fun(Δ⁰ ⋆ Δ[n], C)`. -/
theorem isStronglyReflectiveSubcategory_limitConeObjects_stdSimplex {C : SSet.{u + 1}}
    [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C) (n : ℕ) :
    IsStronglyReflectiveSubcategory.{u, u + 1} (limitConeObjects (Δ[n] : SSet.{u + 1}) C) := by
  have : FunctorToTypes.Small.{u} (Δ[n] : SSet.{u + 1}) := fun d ↦
    have : Finite ((Δ[n] : SSet.{u + 1}).obj d) :=
      Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    inferInstance
  exact isStronglyReflectiveSubcategory_limitConeObjects hC

end

end HigherToposTheory
