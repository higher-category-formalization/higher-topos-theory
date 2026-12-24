module

public import HigherToposTheory.Chapter5.AccessibleCoproducts
public import HigherToposTheory.Chapter5.AccessibleFunctorsDefinition
public import HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter5.YonedaColimitGeneration
public import HigherToposTheory.Chapter6.EquivalenceTestFactorizations
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter4.DiagramDecompositionExtension
import HigherToposTheory.Chapter4.FullKappaSmallColimitPreservation
import HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.LiteralAccessibility
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import all HigherToposTheory.Chapter6.EquivalenceTestFactorizations
import all HigherToposTheory.Chapter6.FiniteLimitStableSubcategories
import all HigherToposTheory.Chapter6.InvertedArrowsSmallGeneration

/-!
# Objects inverted by a small family of accessible functors

Let `C` be an accessible ∞-category, and let `M j : C ⟶ Fun(Δ¹, E j)` be a small family of
accessible functors to the ∞-categories of morphisms of accessible ∞-categories `E j`. We show that
the objects `x` of `C` for which every `M j x` is an equivalence form an accessible subcategory of
`C`, in the sense of
[HTT Definition 5.4.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469) (April 9, 2017).

HTT gets results of this kind from homotopy fiber products (HTT Proposition 5.4.6.6) and
intersections (HTT Proposition 5.4.7.10) of accessible ∞-categories. We use neither. For one functor
`M` the full subcategory is the homotopy fiber product of `C` and `E` over `Fun(Δ¹, E)`, and a
family gives the intersection of these.

## Outline

Choose `κ` such that `C` and all `E j` are `κ`-accessible and all `M j` commute with `κ`-filtered
colimits, and choose `τ` large with respect to `κ` and to the sizes of the values of `M j` at the
`κ`-compact objects. Write an object `x` as the colimit of a diagram of `κ`-compact objects on a
`κ`-filtered partially ordered set `I`. If all `M j x` are equivalences, then by the corrected form
of HTT Lemma 5.5.4.4 every subset of `I` with fewer than `τ` elements lies in a `κ`-filtered subset
`U` with fewer than `τ` elements such that the colimit over `U` has the same property. These `U`
form a `τ`-filtered partially ordered set, and `x` is the colimit over it of the colimits over the
`U` (HTT Corollary 4.2.3.10). So `x` is a `τ`-filtered colimit of `τ`-compact objects with this
property.

## Main results

* `exists_colimitDiagram_nerve_of_directed_subcomplexes`: decomposition of a colimit over a directed
  family of simplicial subsets of the index.
* `isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits`: a criterion for a full
  subcategory to be `κ`-accessible with `κ`-continuous inclusion.
* `exists_filteredColimit_of_equivalenceTests`: common solutions of equivalence tests are
  `τ`-filtered colimits of `τ`-compact solutions.
* `exists_isKappaAccessibleQuasicategory_fullSubcategory_of_isEquivalenceEdge`: the main result.
  `isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge` states it with
  HTT Definitions 5.4.2.1 and 5.4.2.5.
* `isPresentableQuasicategory_fullSubcategory_of_isEquivalenceEdge`: the case of a presentable `C`
  and a class which is stable under small colimits.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Colimits over a directed family of simplicial subsets -/

section Decomposition

open DiagramDecomposition

private theorem colimitConeApex_map {L M C : SSet.{v}} (i : L ⟶ M)
    (e : simplicialRightCone M ⟶ C) :
    colimitConeApex (simplicialRightConeFunctor.map i ≫ e) = colimitConeApex e :=
  congrArg (e.app (op ⦋0⦌)) (simplicialRightConeVertex_map i)

set_option backward.isDefEq.respectTransparency false in
/-- **Decomposition of a colimit.** Let `K` be the union of a directed family of simplicial subsets
`A j`, let `c` be a colimit cone on a diagram `K ⟶ C` and let `q j` be colimit cones on its
restrictions to `A j`. Then the cone points of the `q j` form a diagram on the partially ordered set
of the indices `j`, with a colimit cone whose cone point is that of `c`. -/
theorem exists_colimitDiagram_nerve_of_directed_subcomplexes {K C : SSet.{v}} [C.Quasicategory]
    {J : Type v} [PartialOrder J] [IsDirectedOrder J] (A : J →o K.Subcomplex)
    (hA : (⨆ j, A j) = ⊤) {c : simplicialRightCone K ⟶ C} (hc : IsColimitDiagram c)
    (q : ∀ j, simplicialRightCone (A j : SSet.{v}) ⟶ C)
    (hq : ∀ j, simplicialRightConeDiagram.app (A j : SSet.{v}) ≫ q j =
      (A j).ι ≫ simplicialRightConeDiagram.app K ≫ c)
    (hqc : ∀ j, IsColimitDiagram (q j)) :
    ∃ b : simplicialRightCone (nerve J) ⟶ C, IsColimitDiagram b ∧
      colimitConeApex b = colimitConeApex c ∧
        ∀ j, (simplicialRightConeDiagram.app (nerve J) ≫ b).app (op ⦋0⦌) (nerveEquiv.symm j) =
          colimitConeApex (q j) := by
  let T := subcomplexDiagram A
  obtain ⟨r, hr, hcones⟩ := exists_decomposition_extension T
    (simplicialRightConeDiagram.app K ≫ c) q hq hqc
  have hrc (j : J) : IsColimitDiagram (coneMap T j ≫ r) := (hcones j).symm ▸ hqc j
  obtain ⟨b, hb, hbc⟩ := exists_cone_over_prefix T r hrc c hr
  obtain ⟨h₀, h₁⟩ := (simplexLiftConditions_subcomplexDiagram_iff A).2 fun n σ ↦
    isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram A hA σ
  have hn := isRightAnodyne_nerveInclusion T h₀ h₁
  refine ⟨simplicialRightConeFunctor.map (nerveInclusion T) ≫ b,
    (isColimitDiagram_prefix_iff_nerve T r hrc hn b hb).1 (hbc.symm ▸ hc), ?_, fun j ↦ ?_⟩
  · rw [colimitConeApex_map, ← hbc, colimitConeApex_map]
  · have hbase : simplicialRightConeDiagram.app _ ≫
        simplicialRightConeFunctor.map (nerveInclusion T) ≫ b = nerveInclusion T ≫ r := by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
        Category.assoc, hb]
    rw [hbase, ← hcones j]
    exact congrArg (r.app (op ⦋0⦌)) (coneMap_vertex T j).symm

end Decomposition

/-! ### Full subcategories closed under filtered colimits -/

/-- Let `C` be locally small with small `κ`-filtered colimits, let `P` be a class of objects which
is closed under these colimits, and suppose that every object of `P` is the colimit of a small
`κ`-filtered diagram whose values are equivalent to members of a small set `S` of `κ`-compact
objects of `C` which lie in `P`. Then the full subcategory on `P` is `κ`-accessible and its
inclusion into `C` is `κ`-continuous. -/
theorem isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits {C : SSet.{v}}
    {κ : Cardinal.{w}} (hC : HasSmallKappaFilteredColimits.{v, w, u} C κ)
    [C.Quasicategory] (hloc : IsLocallySmallQuasicategory.{u, v} C)
    {P : ObjectProperty C.HomotopyCategory} [P.IsClosedUnderIsomorphisms]
    (hP : ∀ {K : SSet.{v}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        (∀ k : K _⦋0⦌, P (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) →
            P (HomotopyCategory.mk (colimitConeApex c)))
    {S : Set (C _⦋0⦌)} [Small.{u} S]
    (hS : ∀ s ∈ S, IsKappaCompactObject.{v, w, u} κ s ∧ P (HomotopyCategory.mk s))
    (hPS : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) → ∃ (K : SSet.{v})
      (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C),
        IsColimitDiagram c ∧ (∀ k : K _⦋0⦌, ∃ s ∈ S, Nonempty (HomotopyCategory.mk s ≅
          HomotopyCategory.mk ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) ∧
          Nonempty (HomotopyCategory.mk (colimitConeApex c) ≅ HomotopyCategory.mk x)) :
    IsKappaAccessibleQuasicategory.{v, w, u} (fullSubcategory C P : SSet.{v}) κ ∧
      IsSmallKappaContinuous.{v, w, u} (fullSubcategory C P).ι κ := by
  have : (fullSubcategory C P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory _
  have hι := isFullyFaithful_fullSubcategory_ι P
  -- A colimit cone in `C` on a diagram in the full subcategory lies in the full subcategory.
  have hlift {K : SSet.{v}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
      (d : K ⟶ (fullSubcategory C P : SSet.{v})) (c : simplicialRightCone K ⟶ C)
      (hd : simplicialRightConeDiagram.app K ≫ c = d ≫ (fullSubcategory C P).ι)
      (hc : IsColimitDiagram c) : ∃ c' : simplicialRightCone K ⟶ (fullSubcategory C P : SSet.{v}),
        simplicialRightConeDiagram.app K ≫ c' = d ∧ c' ≫ (fullSubcategory C P).ι = c := by
    have hb (k : K _⦋0⦌) : P (HomotopyCategory.mk
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
      rw [hd]
      exact (mem_fullSubcategory_obj_zero P _).1 (d.app (op ⦋0⦌) k).2
    refine ⟨Subcomplex.lift c (range_rightCone_le hb (hP hK c hc hb)), ?_, Subcomplex.lift_ι _ _⟩
    rw [← cancel_mono (fullSubcategory C P).ι, Category.assoc, Subcomplex.lift_ι, hd]
  have hcol : HasSmallKappaFilteredColimits.{v, w, u} (fullSubcategory C P : SSet.{v}) κ := by
    refine ⟨inferInstance, hC.isRegular, fun {K} _ hK d ↦ ?_⟩
    obtain ⟨c, hd, hc⟩ := hC.exists_colimit hK (d ≫ (fullSubcategory C P).ι)
    obtain ⟨c', hd', rfl⟩ := hlift hK d c hd hc
    exact ⟨c', hd', isColimitDiagram_of_fullSubcategory P c' hc⟩
  have hcont : IsSmallKappaContinuous.{v, w, u} (fullSubcategory C P).ι κ := by
    refine ⟨hcol, inferInstance, fun {K} _ hK c hc ↦ ?_⟩
    obtain ⟨c₁, hd, hc₁⟩ := hC.exists_colimit hK
      ((simplicialRightConeDiagram.app K ≫ c) ≫ (fullSubcategory C P).ι)
    obtain ⟨c₂, hd₂, rfl⟩ := hlift hK _ c₁ hd hc₁
    exact (isColimitDiagram_iff_of_areHomotopic ((areHomotopic_of_isColimitDiagram_same_base
      (isColimitDiagram_of_fullSubcategory P c₂ hc₁) hc hd₂).comp_right _)).1 hc₁
  refine ⟨⟨hcol, ?_⟩, hcont⟩
  obtain ⟨B, hB, hBs, g, hg, hgS⟩ := hloc.exists_isFullyFaithful_essentialImageProperty S
  have hgP (b : B _⦋0⦌) : IsKappaCompactObject.{v, w, u} κ (g.app (op ⦋0⦌) b) ∧
      P (HomotopyCategory.mk (g.app (op ⦋0⦌) b)) := by
    obtain ⟨s, hs, ⟨i⟩⟩ := (hgS _).1 ⟨HomotopyCategory.mk b, ⟨Iso.refl _⟩⟩
    exact ⟨(hS s hs).1.of_iso i, P.prop_of_iso i (hS s hs).2⟩
  let g' : B ⟶ (fullSubcategory C P : SSet.{v}) :=
    Subcomplex.lift g (range_le_fullSubcategory_of_vertices _ _ fun b ↦ (hgP b).2)
  have hg' : g' ≫ (fullSubcategory C P).ι = g := Subcomplex.lift_ι _ _
  refine ⟨B, hB, hBs, g', isFullyFaithful_of_comp_isFullyFaithful hι (hg'.symm ▸ hg),
    fun b ↦ IsKappaCompactObject.of_isFullyFaithful hι hcont (hgP b).1, fun x ↦ ?_⟩
  obtain ⟨K, hK, hKκ, c, hc, hcS, ⟨i⟩⟩ := hPS _ ((mem_fullSubcategory_obj_zero P x.val).1 x.2)
  obtain ⟨d, hd⟩ := exists_areHomotopic_comp_of_essentialImage hg _ fun k ↦ (hgS _).2 (hcS k)
  obtain ⟨c₁, hd₁, hc₁⟩ := hC.exists_colimit hKκ (d ≫ g)
  obtain ⟨j⟩ := (areHomotopic_cones_of_base hc₁ hc (hd₁ ▸ hd)).nonempty_iso_app
    (simplicialRightConeVertex K)
  obtain ⟨c₂, hd₂, rfl⟩ := hlift hKκ (d ≫ g') c₁
    (hd₁.trans ((congrArg (d ≫ ·) hg').symm.trans (Category.assoc _ _ _).symm)) hc₁
  obtain ⟨ff⟩ := hι.ordinary
  exact ⟨K, hK, hKκ, d, c₂, hd₂, isColimitDiagram_of_fullSubcategory P c₂ hc₁,
    ⟨ff.preimageIso (j ≪≫ i)⟩⟩

/-! ### Solutions of equivalence tests as filtered colimits -/

section Tests

variable {X : SSet.{u + 1}} {κ : Cardinal.{u}}

/-- The nerve of a subset of a partially ordered set, as a simplicial subset. -/
private def nerveOfSubset (I : Type v) [PartialOrder I] : Set I →o (nerve I).Subcomplex where
  toFun U := Subcomplex.range (nerveMap U.mono_coe.functor)
  monotone' U V h := by
    rintro d _ ⟨x, rfl⟩
    exact ⟨(nerveMap (Monotone.functor (f := Set.inclusion h) fun _ _ h' ↦ h')).app d x, rfl⟩

private theorem mem_nerveOfSubset {I : Type v} [PartialOrder I] {U : Set I} {n : ℕ}
    (x : (nerve I) _⦋n⦌) (h : ∀ i, x.obj i ∈ U) : x ∈ (nerveOfSubset I U).obj (op ⦋n⦌) := by
  let f : Fin (n + 1) →o U := ⟨fun i ↦ ⟨x.obj i, h i⟩, fun i j hij ↦ leOfHom (x.map (homOfLE hij))⟩
  exact ⟨f.monotone.functor, ComposableArrows.ext (fun _ ↦ rfl) (by subsingleton)⟩

private instance (I : Type v) [PartialOrder I] (U : Set I) :
    Mono (nerveMap U.mono_coe.functor : nerve U ⟶ nerve I) := by
  have h (d : SimplexCategoryᵒᵖ) : Function.Injective ((nerveMap U.mono_coe.functor).app d) :=
    fun a b hab ↦ ComposableArrows.ext
      (fun i ↦ Subtype.ext (congrArg (fun x : (nerve I).obj d ↦ x.obj i) hab)) (by subsingleton)
  have (d : SimplexCategoryᵒᵖ) : Mono ((nerveMap U.mono_coe.functor).app d) :=
    (mono_iff_injective _).2 (h d)
  exact NatTrans.mono_of_mono_app _

/-- **Solutions of equivalence tests are filtered colimits of small solutions.** Let `X` be
`κ`-accessible and let `t` be a family of tests as in
`exists_compact_factorization_of_equivalenceTests`. Then every object at which all tests are
equivalences is the colimit of a small `τ`-filtered diagram of `τ`-compact objects with this
property. -/
theorem exists_filteredColimit_of_equivalenceTests [X.Quasicategory] {τ : Cardinal.{u}}
    [Fact κ.IsRegular] [Fact τ.IsRegular] (hX : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ)
    (hκτ : κ < τ) (hSharp : HasSharpCardinalBound κ τ) (hτ : Cardinal.aleph0 < τ)
    {Γ : Type w} (hΓ : HasCardinalLT Γ τ)
    (t : Γ → ((SSet.uliftFunctor.{u + 2, u + 1}).obj X ⊗ (Δ[1] : SSet.{u + 2}) ⟶ spaces.{u + 1}))
    (ht : ∀ γ, IsContinuousTest κ (t γ))
    (hsmall : ∀ γ x, IsKappaCompactObject.{u + 1, u, u} κ x → ∀ i : (Δ[1] : SSet.{u + 2}) _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((t γ).app (op ⦋0⦌) (ULift.up x, i)))
    {n : X _⦋0⦌} (hn : ∀ γ, IsEquivalenceEdge (equivalenceTestEdge (t γ) n)) :
    ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K) (_ : IsKappaFiltered K τ)
      (b : simplicialRightCone K ⟶ X), IsColimitDiagram b ∧
        (∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, u, u} τ
            ((simplicialRightConeDiagram.app K ≫ b).app (op ⦋0⦌) k) ∧
          ∀ γ, IsEquivalenceEdge (equivalenceTestEdge (t γ)
            ((simplicialRightConeDiagram.app K ≫ b).app (op ⦋0⦌) k))) ∧
          Nonempty (HomotopyCategory.mk (colimitConeApex b) ≅ HomotopyCategory.mk n) := by
  obtain ⟨I, _, _, _, c, hc, hcomp, ⟨e⟩⟩ := exists_poset_colimitCone hX n
  have := small_nerve_poset.{u + 1, u} I
  have hI : IsKappaFiltered (nerve I) κ := isKappaFiltered_nerve_of_isCardinalFiltered I
  have hτκ : τ.IsRegular := Fact.out
  let p : nerve I ⟶ X := coneBase (nerve I) ≫ c
  let j (U : Set I) : nerve U ⟶ nerve I := nerveMap U.mono_coe.functor
  -- The small filtered parts of the diagram on which the tests are equivalences.
  let good (U : Set I) : Prop := HasCardinalLT U τ ∧ IsCardinalFiltered U κ ∧ ∀ γ,
    InducesColimitEquivalence
      (restrictTransformation U ((SSet.uliftFunctor.{u + 2, u + 1}).map p ▷ Δ[1] ≫ t γ))
  have hgood (seed : Set I) (hseed : HasCardinalLT seed τ) : ∃ U, seed ⊆ U ∧ good U :=
    exists_smallFilteredSubposet_inducesColimitEquivalence_of_essentiallySmall (I := I) hκτ hSharp
      hτ hΓ (fun γ ↦ (SSet.uliftFunctor.{u + 2, u + 1}).map p ▷ Δ[1] ≫ t γ)
      (fun γ v ↦ hsmall γ _ (hcomp v.1.down) v.2)
      (fun γ ↦ (inducesColimitEquivalence_iff_testEdge (ht γ) hI hc rfl).2
        ((isEquivalenceEdge_equivalenceTestEdge_congr ⟨e⟩).2 (hn γ))) seed hseed
  let J := {U : Set I // good U}
  have hJ (S : Set J) (hS : HasCardinalLT S τ) : ∃ b, ∀ a ∈ S, a ≤ b := by
    obtain ⟨U, hU, hU'⟩ := hgood (⋃ a : S, a.1.1) (hasCardinalLT_iUnion _ hS fun a ↦ a.1.2.1)
    exact ⟨⟨U, hU'⟩, fun a ha _ hx ↦ hU (Set.mem_iUnion_of_mem ⟨a, ha⟩ hx)⟩
  have : IsDirectedOrder J := ⟨fun a b ↦ by
    obtain ⟨c, hc⟩ := hJ {a, b} (hasCardinalLT_of_finite _ _ hτ.le)
    exact ⟨c, hc a (by simp), hc b (by simp)⟩⟩
  have : Small.{u} J := inferInstance
  have hstage (U : J) : ∃ q : simplicialRightCone (nerve U.1) ⟶ X,
      coneBase (nerve U.1) ≫ q = j U.1 ≫ p ∧ IsColimitDiagram q := by
    have := U.2.2.1
    have : Small.{u} U.1 := small_of_injective Subtype.val_injective
    have := small_nerve_poset.{u + 1, u} U.1
    exact hX.1.exists_colimit (isKappaFiltered_nerve_of_isCardinalFiltered U.1) (j U.1 ≫ p)
  choose q hq hqc using hstage
  let A : J →o (nerve I).Subcomplex := (nerveOfSubset I).comp ⟨Subtype.val, fun _ _ h ↦ h⟩
  have hA : (⨆ U, A U) = ⊤ := by
    refine top_unique fun d x _ ↦ ?_
    induction d using Opposite.rec with | _ d
    induction d using SimplexCategory.rec with | _ m
    obtain ⟨U, hU, hU'⟩ := hgood (Set.range x.obj)
      ((hasCardinalLT_of_finite (Fin (m + 1)) τ hτ.le).of_surjective (Set.rangeFactorization _)
        Set.rangeFactorization_surjective)
    rw [Subfunctor.iSup_obj, Set.mem_iUnion]
    exact ⟨⟨U, hU'⟩, mem_nerveOfSubset x fun i ↦ hU ⟨i, rfl⟩⟩
  let ε (U : J) : nerve U.1 ⟶ (A U : SSet.{u + 1}) := Subcomplex.toRange (j U.1)
  have hε (U : J) : IsIso (ε U) := inferInstanceAs (IsIso (Subcomplex.toRange (j U.1)))
  obtain ⟨b, hb, hbc, hbU⟩ := exists_colimitDiagram_nerve_of_directed_subcomplexes A hA hc
    (fun U ↦ simplicialRightConeFunctor.map (inv (ε U)) ≫ q U)
    (fun U ↦ by
      rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map, Category.assoc]
      refine (congrArg (inv (ε U) ≫ ·) (hq U)).trans ((IsIso.inv_comp_eq _).2 ?_)
      rfl)
    (fun U ↦ ((isCofinal_of_isIso (inv (ε U))).isColimitDiagram_reindex_iff (q U)).2 (hqc U))
  refine ⟨nerve J, small_nerve_poset.{u + 1, u} J,
    (isKappaFiltered_iff_shared _ _).2 (isKappaFiltered_nerve_of_upperBounds hτκ hJ), b, hb,
    fun k ↦ ?_, ⟨eqToIso (congrArg HomotopyCategory.mk hbc) ≪≫ e⟩⟩
  obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective k
  rw [(hbU U).trans (colimitConeApex_map (inv (ε U)) (q U))]
  have := U.2.2.1
  have : Small.{u} U.1 := small_of_injective Subtype.val_injective
  have := small_nerve_poset.{u + 1, u} U.1
  refine ⟨IsKappaCompactObject.of_isColimitDiagram_smallCardinal (hX.1.of_le hτκ hκτ.le)
    (hasCardinalLT_nerve_of_partialOrder hτ.le U.2.1) (q U) (hqc U) fun l ↦ ?_, fun γ ↦ ?_⟩
  · refine Eq.mpr (congrArg (fun f : nerve U.1 ⟶ X ↦
      IsKappaCompactObject.{u + 1, u, u} τ (f.app (op ⦋0⦌) l)) (hq U)) ?_
    exact (hcomp ((j U.1).app (op ⦋0⦌) l)).of_le hτκ hκτ.le
  · refine (inducesColimitEquivalence_iff_testEdge (ht γ)
      (isKappaFiltered_nerve_of_isCardinalFiltered U.1) (hqc U) (hq U)).1 ?_
    have h := U.2.2.2 γ
    unfold restrictTransformation at h
    rw [← Category.assoc, ← comp_whiskerRight, ← Functor.map_comp] at h
    exact h

end Tests

/-! ### Objects inverted by accessible functors -/

open FunctorEquivalenceTest

private theorem isEquivalenceEdge_edgeOfArrowVertex_iff {C : SSet.{v}} [C.Quasicategory]
    (x : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌) :
    IsEquivalenceEdge (edgeOfArrowVertex x) ↔ IsIso (homMk (arrowVertexEdge x)) :=
  ⟨isIso_homMk_of_edge_eq _ _ rfl, isIso_homMk_of_edge_eq _ _ rfl⟩

/-- **Objects inverted by a small family of accessible functors.** Let `C` and the members of the
small family `E j` be accessible, and let `M j : C ⟶ Fun(Δ¹, E j)` be functors, each of which
commutes with small `ρ`-filtered colimits for some `ρ`. Let `P` be the class of the objects `x` such
that every `M j x` is an equivalence of `E j`. For some small regular cardinal `τ` the full
subcategory on `P` is `τ`-accessible, and its inclusion into `C` is `τ`-continuous. -/
theorem exists_isKappaAccessibleQuasicategory_fullSubcategory_of_isEquivalenceEdge
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsAccessibleQuasicategory.{u, u + 1} C)
    {J : Type u} {E : J → SSet.{u + 1}} [∀ j, (E j).Quasicategory]
    (hE : ∀ j, IsAccessibleQuasicategory.{u, u + 1} (E j))
    {M : ∀ j, C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (E j)}
    (hM : ∀ j, ∃ ρ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (M j) ρ)
    {P : ObjectProperty C.HomotopyCategory}
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      ∀ j, IsEquivalenceEdge (edgeOfArrowVertex ((M j).app (op ⦋0⦌) x))) :
    ∃ τ : Cardinal.{u},
      IsKappaAccessibleQuasicategory.{u + 1, u, u} (fullSubcategory C P : SSet.{u + 1}) τ ∧
        IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C P).ι τ := by
  choose ρ hρ using hM
  obtain ⟨κ, hκ, hρκ, hCκ, hEκ⟩ : ∃ κ : Cardinal.{u}, κ.IsRegular ∧ (∀ j, ρ j ≤ κ) ∧
      IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ ∧
      ∀ j, IsKappaAccessibleQuasicategory.{u + 1, u, u} (E j) κ := by
    obtain ⟨-, κC, hκC⟩ := id hC
    choose _ κE hκE using hE
    let μ : Cardinal.{u} := max Cardinal.aleph0 (max (Cardinal.sum ρ) (max κC (Cardinal.sum κE)))
    have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hle : μ ≤ Order.succ ((2 : Cardinal.{u}) ^ μ) :=
      (Cardinal.cantor μ).le.trans (Order.le_succ _)
    have hreg : (Order.succ ((2 : Cardinal.{u}) ^ μ)).IsRegular :=
      Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le)
    have hB : max (Cardinal.sum ρ) (max κC (Cardinal.sum κE)) ≤ μ := le_max_right _ _
    exact ⟨_, hreg, fun j ↦ (Cardinal.le_sum ρ j).trans (((le_max_left _ _).trans hB).trans hle),
      hκC.of_hasSharpCardinalBound hreg (hasSharpCardinalBound_succ_two_pow
        ((le_max_left _ _).trans ((le_max_right _ _).trans hB)) hμ),
      fun j ↦ (hκE j).of_hasSharpCardinalBound hreg (hasSharpCardinalBound_succ_two_pow
        ((Cardinal.le_sum κE j).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hB)))
        hμ)⟩
  -- The source and the target of `M j` commute with `κ`-filtered colimits.
  have hMκ (j : J) (i : Fin 2) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
      (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) :
      IsColimitDiagram (c ≫ M j ≫ arrowEndpoint (E j) i) := by
    have h := (hρ j).preserves_colimit (hK.of_le (hρ j).domain.isRegular (hρκ j)) c hc
    have h' := (isColimitDiagram_functorSimplicialSet_iff (c ≫ M j) fun s ↦
      (hEκ j).1.exists_colimit hK _).1 h (stdSimplex.obj₀Equiv.symm i)
    exact h'
  choose Γ H hH hdet using fun j ↦ exists_detecting_functors (hEκ j)
  let T (γ : Σ j, Γ j) := transportedTest (M γ.1) (H γ.1 γ.2)
  obtain ⟨Q₀, r₀, -, hQ₀⟩ := exists_compact_representatives hC κ
  obtain ⟨μ₀, hμ₀⟩ := exists_isEssentiallyCardinalSmallSpace_lift
    fun q : (Σ j, Γ j) × Q₀ × Fin 2 ↦
      (M q.1.1 ≫ arrowEndpoint (E q.1.1) q.2.2 ≫ H q.1.1 q.1.2).app (op ⦋0⦌) (r₀ q.2.1)
  obtain ⟨τ, hτ, hτ₀, hκτ, hSharp, hΓτ, hμτ⟩ : ∃ τ : Cardinal.{u}, τ.IsRegular ∧
      Cardinal.aleph0 < τ ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧
        Cardinal.mk (Σ j, Γ j) < τ ∧ μ₀ < τ := by
    let μ : Cardinal.{u} := max Cardinal.aleph0 (max κ (max (Cardinal.mk (Σ j, Γ j)) μ₀))
    have hμ : Cardinal.aleph0 ≤ μ := le_max_left _ _
    have hlt : μ < Order.succ ((2 : Cardinal.{u}) ^ μ) :=
      (Cardinal.cantor μ).trans (Order.lt_succ _)
    have hB : max κ (max (Cardinal.mk (Σ j, Γ j)) μ₀) ≤ μ := le_max_right _ _
    exact ⟨_, Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le), hμ.trans_lt hlt,
      ((le_max_left _ _).trans hB).trans_lt hlt,
      hasSharpCardinalBound_succ_two_pow ((le_max_left _ _).trans hB) hμ,
      ((le_max_left _ _).trans ((le_max_right _ _).trans hB)).trans_lt hlt,
      ((le_max_right _ _).trans ((le_max_right _ _).trans hB)).trans_lt hlt⟩
  obtain ⟨Q, r, hr, hQ⟩ := exists_compact_representatives hC τ
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : Fact τ.IsRegular := ⟨hτ⟩
  -- An object lies in `P` if and only if the tests given by the functors `H j γ` hold.
  have htest (x : C _⦋0⦌) :
      P (HomotopyCategory.mk x) ↔ ∀ γ, IsEquivalenceEdge (equivalenceTestEdge (T γ) x) := by
    rw [hP, Sigma.forall]
    refine forall_congr' fun j ↦ (hdet j _).trans (forall_congr' fun γ ↦ ?_)
    exact (isEquivalenceEdge_transportedTest_iff (M j) (H j γ) x).symm
  have : P.IsClosedUnderIsomorphisms := ⟨fun {x y} e hx ↦ by
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    exact (htest y).2 fun γ ↦ (isEquivalenceEdge_equivalenceTestEdge_congr ⟨e⟩).1
      ((htest x).1 hx γ)⟩
  refine ⟨τ, isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits
    (hCκ.1.of_le hτ hκτ.le) hC.1 (fun {K} _ hK c hc hk ↦ (hP _).2 fun j ↦ ?_)
    (S := r '' {q | P (HomotopyCategory.mk (r q))}) ?_ fun x hx ↦ ?_⟩
  · exact (isEquivalenceEdge_edgeOfArrowVertex_iff _).2 (isIso_apex_of_isColimitDiagram (c ≫ M j)
      (hMκ j 0 (hK.of_le hκ hκτ.le) c hc) (hMκ j 1 (hK.of_le hκ hκτ.le) c hc) fun k ↦
        (isEquivalenceEdge_edgeOfArrowVertex_iff _).1 ((hP _).1 (hk k) j))
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hr q, hq⟩
  · obtain ⟨K, hK, hKτ, b, hb, hbK, e⟩ := exists_filteredColimit_of_equivalenceTests hCκ hκτ hSharp
      hτ₀ ((hasCardinalLT_iff_cardinal_mk_lt _ _).2 hΓτ) T
      (fun γ ↦ isContinuousTest_transportedTest fun i {K} _ hK c hc ↦ by
        have h := hH γ.1 γ.2 hK _ (hMκ γ.1 i hK c hc)
        exact h)
      (fun γ x hx i ↦ by
        obtain ⟨j, hj⟩ := transportedTest_app (M γ.1) (H γ.1 γ.2) x i
        rw [hj]
        obtain ⟨p, ⟨e⟩⟩ := hQ₀ x hx
        exact isEssentiallyCardinalSmallSpace_lift_congr
          ((mapHomotopyCategory (M γ.1 ≫ arrowEndpoint (E γ.1) j ≫ H γ.1 γ.2)).mapIso e)
          (hμ₀ τ hμτ (γ, p, j)))
      ((htest x).1 hx)
    refine ⟨K, hK, hKτ, b, hb, fun k ↦ ?_, e⟩
    obtain ⟨q, ⟨i⟩⟩ := hQ _ (hbK k).1
    exact ⟨r q, ⟨q, P.prop_of_iso i.symm ((htest _).2 (hbK k).2), rfl⟩, ⟨i⟩⟩

section Corollaries

variable {C : SSet.{u + 1}} [C.Quasicategory] {J : Type u} {E : J → SSet.{u + 1}}
  [∀ j, (E j).Quasicategory] {M : ∀ j, C ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (E j)}
  {P : ObjectProperty C.HomotopyCategory}

/-- **The objects inverted by a small family of accessible functors form an accessible
subcategory**, in the sense of
[HTT Definition 5.4.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469): the full
subcategory is accessible, and its inclusion is an accessible functor. Accessibility is that of HTT
Definitions 5.4.2.1 and 5.4.2.5. -/
theorem isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge
    (hC : IsIndAccessible.{u} C) (hE : ∀ j, IsIndAccessible.{u} (E j))
    (hM : ∀ j, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (M j))
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      ∀ j, IsEquivalenceEdge (edgeOfArrowVertex ((M j).app (op ⦋0⦌) x))) :
    IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) ∧
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory C P).ι := by
  have : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨τ, h₁, h₂⟩ := exists_isKappaAccessibleQuasicategory_fullSubcategory_of_isEquivalenceEdge
    (isIndAccessible_iff.1 hC) (fun j ↦ isIndAccessible_iff.1 (hE j)) (fun j ↦ (hM j).2) hP
  have h : IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) :=
    ⟨τ, isIndKappaAccessible_iff.2 h₁⟩
  exact ⟨h, AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 h, τ, h₂⟩

/-- If `C` is presentable and the class of the objects inverted by a small family of accessible
functors is stable under small colimits, then the full subcategory on this class is presentable. -/
theorem isPresentableQuasicategory_fullSubcategory_of_isEquivalenceEdge
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hE : ∀ j, IsAccessibleQuasicategory.{u, u + 1} (E j))
    (hM : ∀ j, ∃ ρ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (M j) ρ)
    (hP : ∀ x : C _⦋0⦌, P (HomotopyCategory.mk x) ↔
      ∀ j, IsEquivalenceEdge (edgeOfArrowVertex ((M j).app (op ⦋0⦌) x)))
    (hPc : IsStableUnderSmallColimits.{u} P) :
    IsPresentableQuasicategory.{u, u + 1} (fullSubcategory C P : SSet.{u + 1}) := by
  have : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨τ, h, -⟩ := exists_isKappaAccessibleQuasicategory_fullSubcategory_of_isEquivalenceEdge
    hC.1 hE hM hP
  exact ⟨⟨hC.1.1.of_isFullyFaithful (isFullyFaithful_fullSubcategory_ι P), τ, h⟩,
    IsStableUnderSmallColimits.admitsSmallColimits hPc hC.2⟩

end Corollaries

end

end HigherToposTheory
