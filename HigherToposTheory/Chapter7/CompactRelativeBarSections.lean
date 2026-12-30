module

public import HigherToposTheory.Chapter1.RealizationHausdorff
public import HigherToposTheory.Chapter1.RealizedOpenCells
public import HigherToposTheory.Chapter1.SingularWeakEquivalences
public import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
public import HigherToposTheory.Chapter7.RelativeSingularPresheaf
public import Mathlib.Topology.CompactOpen

import all HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
import HigherToposTheory.Chapter1.RealizationProductProbes
import HigherToposTheory.Chapter1.SimplicialJoin
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Functor.KanExtension.DenseAtYoneda
import Mathlib.Topology.DiscreteSubset

/-!
# Compact-source filtered bar comparison on spaces over a base (toward HTT Remark 7.3.4.13)

This module formalizes the compact-source filtered homotopy-colimit bar comparison
toward [HTT Remark 7.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=795)
(April 9, 2017, printed p. 777), for an arbitrary compact Hausdorff base `X`, an
arbitrary small ordinary filtered category `I` (retaining parallel arrows), and a
strict diagram `Y : I ⥤ Over X`:

1. **Compact cell support and finite simplicial subcomplex factorization**:
   every compact subset of a `T1` closure-finite weak-topology cell partition meets
   only finitely many cells (`finite_cells_meeting`, `compact_subset_finite_cells`),
   so every compact subset of an ordinary simplicial realization `|S|` lies in the
   closed range of `|A| → |S|` for a finite subcomplex `A : S.Subcomplex`
   (`exists_finite_subcomplex_of_isCompact_realization`).
2. **Closed quotient restriction and thin realization closed pullback**:
   restricting a quotient map to the preimage of a closed subspace remains a quotient
   (`isQuotientMap_restrictPreimage_of_isClosed`, `continuous_desc_closed`,
   `restrictedPullbackHomeomorph`). For any simplicial space `E : SimplicialObject TopCat`
   labeled over a discrete simplicial set `π : E ⟶ K ⋙ TopCat.discrete` and any
   simplicial subcomplex `L : K.Subcomplex`, the thin topological realization
   `ThinRealization (labeledSubspace E π L)` embeds as a closed subspace of
   `ThinRealization E` homeomorphic to the label preimage `(thinRealizationLabel π) ⁻¹' |L|`
   and to the topological pullback `ThinRealization E ×_{|K|} |L|`
   (`thinRealizationSubcomplexHomeomorph`, `isClosedEmbedding_thinRealizationSubcomplex`,
   `thinRealizationSubcomplexPullbackHomeomorph`).
3. **Relative compact-open exponential law and quotient prism descent**:
   for locally compact `A`, continuous families `A × P → Y` over `X` correspond
   canonically and naturally to continuous maps `P → OverMaps a p` into the
   compact-open space of maps over `X` (`relativeEquiv`, `relativeHomeomorph`,
   `natural_param`, `natural_domain`, `natural_stage`), and quotient-invariant
   over-`X` families descend across `Q × P → A × P` for locally compact `P`
   (`descend`, `descend_pullback`). Specializing to `A = X` identifies
   `relativeSingularSet p ⊤` naturally with `TopCat.toSSet.obj (TopCat.of (OverSections p))`
   (`relativeSingularSetIsoSingularOverSections`).
4. **Compact-source filtered bar comparison**:
   for compact Hausdorff `X`, small ordinary filtered `I`, and `Y : I ⥤ Over X`,
   the thin topological bar `thinBar Y : Over X`, diagonal simplicial bar
   `diagBar (relativeSectionDiagram Y) : SSet`, and explicit natural comparison
   `barComparison Y : diagBar (relativeSectionDiagram Y) ⟶ relativeSingularSet (thinBar Y) ⊤`
   induce a weak homotopy equivalence both on the continuous section-space adjoint
   `barComparisonAdjoint Y : C(|diagBar (relativeSectionDiagram Y)|, OverSections (thinBar Y))`
   (`isWeakHomotopyEquivalence_barComparisonAdjoint`) and on geometric realization
   (`simplicialGeometricWeakEquivalences_barComparison`), naturally in `Y` and
   compatible with every stage inclusion `i : I`.

## Scope note

This module establishes the independent compact-source bar comparison receiver of
Hub `#4073` / `#4686`. It does **not** prove the full printed Remark 7.3.4.13
(which additionally depends on the §7.1 geometric-model equivalence, coherent
filtered diagram strictification in `Top_{/X}`, and the converse of Remark 7.3.1.5).

## Attribution

Mathematical design and standalone Mathlib kernels adapted from `@Yonoha`
(Keima Akasaka) on Hub issue
[#4073](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073):
- Generic compact cell support (`finite_cells_meeting`, `compact_subset_finite_cells`):
  adapted from `@Yonoha`,
  [#4073#issuecomment-8026177331](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8026177331).
- Closed quotient restriction and topological pullback kernel (`preimage_image_restrict`,
  `isQuotientMap_restrictPreimage_of_isClosed`, `continuous_desc_closed`,
  `restrictedPullbackHomeomorph`) and thin-realization closed-pullback design:
  adapted from `@Yonoha`,
  [#4073#issuecomment-8029157662](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8029157662).
- Relative compact-open exponential law and quotient descent (`OverMaps`, `Family`,
  `relativeEquiv`, `relativeHomeomorph`, `natural_param`, `natural_domain`,
  `natural_stage`, `descend`, `descend_pullback`):
  adapted from `@Yonoha`,
  [#4073#issuecomment-8030151611](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8030151611).
- Arbitrary small ordinary filtered category extension via
  `exists_rightCone_nerve_of_isFiltered`, collapse maps, and prism formulas:
  adapted from `@Yonoha`,
  [#4073#issuecomment-8031374941](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4073#issuecomment-8031374941).
-/

public section

open CategoryTheory Convexity Limits MonoidalCategory CartesianMonoidalCategory
  Opposite Set SSet TopologicalSpace Topology
open scoped Simplicial

universe u v w z t

namespace HigherToposTheory
namespace CompactRelativeBarSections

noncomputable section

/-! ### Section 1: Compact cell support and finite simplicial subcomplex factorization -/

section CompactCellSupport

variable {X : Type u} {I : Type v} [TopologicalSpace X] [T1Space X]

/-- A compact subset of a `T1` closure-finite, weak-topology cell partition meets
only finitely many of the mutually disjoint cells. Adapted from `@Yonoha`,
`#4073#issuecomment-8026177331`. -/
theorem finite_cells_meeting (C K : Set X) (E D : I → Set X)
    (disj : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (closureFinite : ∀ i, ∃ s : Set I, s.Finite ∧ D i ⊆ ⋃ j ∈ s, E j)
    (weakTopology : ∀ A : Set X, A ⊆ C → (∀ i, IsClosed (A ∩ D i)) → IsClosed A)
    (hK : IsCompact K) (hKC : K ⊆ C) :
    {i | (K ∩ E i).Nonempty}.Finite := by
  classical
  let J : Set I := {i | (K ∩ E i).Nonempty}
  have pick : ∀ j : J, ∃ x : X, x ∈ K ∩ E j.val := fun j ↦ j.property
  choose p hp using pick
  have pinj : Function.Injective p := by
    intro i j h
    apply Subtype.ext
    by_contra hn
    exact Set.disjoint_left.mp (disj hn) (hp i).2 (h.symm ▸ (hp j).2)
  have hRK : Set.range p ⊆ K := by
    rintro _ ⟨i, rfl⟩
    exact (hp i).1
  have finite_inter (i : I) : (Set.range p ∩ D i).Finite := by
    obtain ⟨s, hs, hcover⟩ := closureFinite i
    have hf : (Subtype.val ⁻¹' s : Set J).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn hs
    apply (hf.image p).subset
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    have h := hcover hj
    simp only [Set.mem_iUnion] at h
    obtain ⟨k, hk, hpk⟩ := h
    have hEq : j.val = k := by
      by_contra hn
      exact Set.disjoint_left.mp (disj hn) (hp j).2 hpk
    refine ⟨j, ?_, rfl⟩
    change j.val ∈ s
    rw [hEq]
    exact hk
  have allClosed (A : Set X) (hA : A ⊆ Set.range p) : IsClosed A := by
    apply weakTopology A (hA.trans (hRK.trans hKC))
    intro i
    apply Set.Finite.isClosed
    exact (finite_inter i).subset (fun _ h ↦ ⟨hA h.1, h.2⟩)
  have rangeCompact : IsCompact (Set.range p) :=
    hK.of_isClosed_subset (allClosed _ Set.Subset.rfl) hRK
  have rangeDiscrete : IsDiscrete (Set.range p) :=
    isDiscrete_iff_forall_mem_exists_isClosed.mpr
      (fun A hA ↦ ⟨A, allClosed A hA, Set.inter_eq_left.mpr hA⟩)
  have hJ : Finite J := (Set.finite_range_iff pinj).mp (rangeCompact.finite rangeDiscrete)
  exact Set.finite_coe_iff.mp hJ

/-- Every compact subset of a `T1` closure-finite, weak-topology cell partition is
covered by finitely many cells. Adapted from `@Yonoha`, `#4073#issuecomment-8026177331`. -/
theorem compact_subset_finite_cells (C K : Set X) (E D : I → Set X)
    (disj : Pairwise (fun i j ↦ Disjoint (E i) (E j)))
    (closureFinite : ∀ i, ∃ s : Set I, s.Finite ∧ D i ⊆ ⋃ j ∈ s, E j)
    (weakTopology : ∀ A : Set X, A ⊆ C → (∀ i, IsClosed (A ∩ D i)) → IsClosed A)
    (cover : C ⊆ ⋃ i, E i)
    (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ s : Set I, s.Finite ∧ K ⊆ ⋃ j ∈ s, E j := by
  refine ⟨{i | (K ∩ E i).Nonempty}, finite_cells_meeting C K E D disj closureFinite
    weakTopology hK hKC, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover (hKC hx))
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x, hx, hi⟩, hi⟩⟩

end CompactCellSupport

section RealizationFiniteSubcomplex

theorem finsetEnum_card_eq {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    I.card = (I.card - 1) + 1 := by
  have := Finset.card_pos.mpr hI
  omega

/-- Strictly increasing enumeration of a nonempty subset `I ⊆ Fin (n + 1)` as a
morphism `⦋I.card - 1⦌ ⟶ ⦋n⦌` in `SimplexCategory`. -/
@[expose] def finsetEnum {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    ⦋I.card - 1⦌ ⟶ ⦋n⦌ :=
  let e := I.orderIsoOfFin (finsetEnum_card_eq I hI)
  SimplexCategory.Hom.mk ⟨fun j ↦ (e j).val, fun _ _ hij ↦ e.monotone hij⟩

private theorem finsetEnum_injective {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Function.Injective (finsetEnum I hI).toOrderHom := by
  intro a b hab
  unfold finsetEnum at hab
  exact (I.orderIsoOfFin (finsetEnum_card_eq I hI)).injective (Subtype.ext hab)

private theorem finsetEnum_mem {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty)
    (j : Fin ((I.card - 1) + 1)) : (finsetEnum I hI).toOrderHom j ∈ I := by
  unfold finsetEnum
  exact (I.orderIsoOfFin (finsetEnum_card_eq I hI) j).property

private theorem range_finsetEnum {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty) :
    Set.range (finsetEnum I hI).toOrderHom = (I : Set (Fin (n + 1))) := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    exact finsetEnum_mem I hI j
  · intro hx
    let e := I.orderIsoOfFin (finsetEnum_card_eq I hI)
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- For a barycentric vector `w` whose support is contained in a nonempty `I`, restrict
`w` to a barycentric vector on `Fin ((I.card - 1) + 1)`. -/
private def restrictWeights {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty)
    (w : StdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, w.weights j ≠ 0 → j ∈ I) :
    StdSimplex ℝ (Fin ((I.card - 1) + 1)) where
  weights := Finsupp.onFinset Finset.univ (fun k ↦ w.weights ((finsetEnum I hI).toOrderHom k))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg k := by
    change 0 ≤ w.weights ((finsetEnum I hI).toOrderHom k)
    exact w.nonneg _
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    have hsum : ∑ k : Fin ((I.card - 1) + 1), w.weights ((finsetEnum I hI).toOrderHom k) =
        ∑ j ∈ I, w.weights j := by
      let e := I.orderIsoOfFin (finsetEnum_card_eq I hI)
      calc
        ∑ k : Fin ((I.card - 1) + 1), w.weights ((finsetEnum I hI).toOrderHom k)
            = ∑ k : Fin ((I.card - 1) + 1), w.weights (e k).val := rfl
        _ = ∑ x : I, w.weights x.val :=
            Fintype.sum_equiv e.toEquiv _ _ (fun _ ↦ rfl)
        _ = ∑ j ∈ I, w.weights j := Finset.sum_coe_sort I w.weights
    rw [hsum]
    have hsub : w.weights.support ⊆ I := fun j hj ↦ hw j (Finsupp.mem_support_iff.mp hj)
    calc
      ∑ j ∈ I, w.weights j = ∑ j ∈ w.weights.support, w.weights j :=
        (Finset.sum_subset hsub (fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj)).symm
      _ = 1 := w.total

private theorem restrictWeights_weights {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty)
    (w : StdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, w.weights j ≠ 0 → j ∈ I)
    (k : Fin ((I.card - 1) + 1)) :
    (restrictWeights I hI w hw).weights k = w.weights ((finsetEnum I hI).toOrderHom k) := rfl

private theorem map_restrictWeights {n : ℕ} (I : Finset (Fin (n + 1))) (hI : I.Nonempty)
    (w : StdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, w.weights j ≠ 0 → j ∈ I) :
    (restrictWeights I hI w hw).map (finsetEnum I hI).toOrderHom = w := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map]
  by_cases hj : j ∈ I
  · have hmem : j ∈ Set.range (finsetEnum I hI).toOrderHom := by
      rw [range_finsetEnum]; exact hj
    obtain ⟨k, rfl⟩ := hmem
    rw [Finsupp.mapDomain_apply_of_injective (finsetEnum_injective I hI)]
    rfl
  · rw [Finsupp.mapDomain_of_notMem_range]
    · by_contra hne
      exact hj (hw j (Ne.symm hne))
    · rw [range_finsetEnum]; exact hj

private theorem restrictWeights_positive_support {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ∀ k, 0 < (restrictWeights w.weights.support w.support_weights_nonempty w
      (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)).weights k := by
  intro k
  rw [restrictWeights_weights]
  have hmem : (finsetEnum w.weights.support w.support_weights_nonempty).toOrderHom k ∈
      w.weights.support :=
    finsetEnum_mem w.weights.support w.support_weights_nonempty k
  exact lt_of_le_of_ne (w.nonneg _) (Finsupp.mem_support_iff.mp hmem).symm

private theorem map_positive_of_epi {p q : ℕ} (φ : ⦋p⦌ ⟶ ⦋q⦌) [hφ : Epi φ]
    (w : PositiveBarycentric p) : ∀ j, 0 < (w.val.map φ.toOrderHom).weights j := by
  intro j
  obtain ⟨k, rfl⟩ := (SimplexCategory.epi_iff_surjective.mp hφ) j
  apply lt_of_le_of_ne ((w.val.map φ.toOrderHom).nonneg _)
  intro h
  have hs : φ.toOrderHom k ∈ (w.val.map φ.toOrderHom).weights.support := by
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.val.nonneg i)]
    exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr (ne_of_gt (w.property k)), rfl⟩
  exact Finsupp.mem_support_iff.mp hs h.symm

/-- Every compact subset of the ordinary geometric realization `|S|` of a simplicial
set `S` lies in the range of `|A| → |S|` for some finite subcomplex `A : S.Subcomplex`.
Uses the generic cell-finiteness theorem `finite_cells_meeting` adapted from `@Yonoha`,
`#4073#issuecomment-8026177331`. -/
theorem exists_finite_subcomplex_of_isCompact_realization (S : SSet.{u}) {K : Set |S|}
    (hK : IsCompact K) :
    ∃ A : S.Subcomplex, A.toSSet.Finite ∧ K ⊆ Set.range (toTop.map A.ι) := by
  classical
  let : T2Space |S| := t2Space_realization S
  let E : S.N → Set |S| := fun s ↦
    Set.range (fun w : PositiveBarycentric s.dim ↦ realizationPoint s.simplex w.val)
  let D : S.N → Set |S| := fun s ↦ Set.range (realizationPoint s.simplex)
  have hdisj : Pairwise (fun s t : S.N ↦ Disjoint (E s) (E t)) := by
    intro s t hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨w₁, rfl⟩ ⟨w₂, hEq⟩
    have hbij := (bijective_positive_realizationPoint S).1
      (a₁ := (⟨s, w₁⟩ : Σ r : S.N, PositiveBarycentric r.dim))
      (a₂ := ⟨t, w₂⟩) hEq.symm
    exact hne (congrArg Sigma.fst hbij)
  have hcover : (Set.univ : Set |S|) ⊆ ⋃ s : S.N, E s := by
    intro z _
    obtain ⟨s, w, hw⟩ := exists_positive_realizationPoint S z
    exact Set.mem_iUnion.mpr ⟨s, w, hw⟩
  have hclosureFinite : ∀ s : S.N, ∃ M : Set S.N, M.Finite ∧ D s ⊆ ⋃ t ∈ M, E t := by
    intro s
    let nonEmptySubsets : Finset {I : Finset (Fin (s.dim + 1)) // I.Nonempty} :=
      (Finset.univ.filter (fun I : Finset (Fin (s.dim + 1)) ↦ I.Nonempty)).attach.map
        ⟨fun I ↦ ⟨I.val, (Finset.mem_filter.mp I.property).2⟩,
          fun a b h ↦ Subtype.ext (congrArg (fun x : {I : Finset (Fin (s.dim + 1)) // I.Nonempty} ↦ x.val) h)⟩
    let pickCell : {I : Finset (Fin (s.dim + 1)) // I.Nonempty} → S.N := fun I ↦
      let hnd := S.exists_nonDegenerate (S.map (finsetEnum I.val I.property).op s.simplex)
      let y := hnd.choose_spec.choose_spec.2.choose
      SSet.N.mk y.val y.property
    refine ⟨(nonEmptySubsets.image pickCell : Set S.N), Finset.finite_toSet _, ?_⟩
    rintro _ ⟨w, rfl⟩
    let I : {I : Finset (Fin (s.dim + 1)) // I.Nonempty} :=
      ⟨w.weights.support, w.support_weights_nonempty⟩
    have hI : I ∈ nonEmptySubsets := by
      simp only [nonEmptySubsets, Finset.mem_map, Finset.mem_attach, true_and]
      exact ⟨⟨I.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, I.property⟩⟩, rfl⟩
    let w' : PositiveBarycentric (I.val.card - 1) :=
      ⟨restrictWeights I.val I.property w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj),
        restrictWeights_positive_support w⟩
    have hw' : w'.val.map (finsetEnum I.val I.property).toOrderHom = w :=
      map_restrictWeights I.val I.property w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)
    let hnd := S.exists_nonDegenerate (S.map (finsetEnum I.val I.property).op s.simplex)
    let d := hnd.choose
    let φ : ⦋I.val.card - 1⦌ ⟶ ⦋d⦌ := hnd.choose_spec.choose
    have : Epi φ := hnd.choose_spec.choose_spec.1
    let y : S.nonDegenerate d := hnd.choose_spec.choose_spec.2.choose
    have hy : S.map (finsetEnum I.val I.property).op s.simplex = S.map φ.op y.val :=
      hnd.choose_spec.choose_spec.2.choose_spec
    refine Set.mem_iUnion.mpr ⟨pickCell I, Set.mem_iUnion.mpr ⟨Finset.mem_coe.mpr
      (Finset.mem_image_of_mem pickCell hI), ?_⟩⟩
    refine ⟨⟨w'.val.map φ.toOrderHom, map_positive_of_epi φ w'⟩, ?_⟩
    change realizationPoint y.val (w'.val.map φ.toOrderHom) = realizationPoint s.simplex w
    rw [← realizationPoint_map φ, ← hy, realizationPoint_map (finsetEnum I.val I.property), hw']
  have hweak : ∀ A : Set |S|, A ⊆ Set.univ → (∀ s : S.N, IsClosed (A ∩ D s)) → IsClosed A := by
    intro A _ hA
    apply (TopCat.isClosed_iff_of_isColimit _ (isColimitOfPreserves toTop (denseAtUliftYoneda S)) A).mpr
    rintro ⟨⟨m⟩, ⟨⟩, f⟩
    let f' : (Δ[m] : SSet.{u}) ⟶ S := f
    change IsClosed ((toTop.map f') ⁻¹' A)
    let x : S _⦋m⦌ := SSet.yonedaEquiv f'
    obtain ⟨d, φ, _, y, hy⟩ := S.exists_nonDegenerate x
    have hEq : f' = SSet.stdSimplex.map φ ≫ SSet.yonedaEquiv.symm y.val := by
      rw [SSet.yonedaEquiv_symm_naturality_left, ← hy]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv f').symm
    have hEqTop : toTop.map f' =
        toTop.map (SSet.stdSimplex.map φ) ≫ toTop.map (SSet.yonedaEquiv.symm y.val) := by
      rw [hEq, Functor.map_comp]
    have hpre : (toTop.map f') ⁻¹' A =
        (toTop.map (SSet.stdSimplex.map φ)) ⁻¹'
          ((toTop.map (SSet.yonedaEquiv.symm y.val)) ⁻¹' (A ∩ D (SSet.N.mk y.val y.property))) := by
      rw [hEqTop]
      ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff]
      change toTop.map (SSet.yonedaEquiv.symm y.val) (toTop.map (SSet.stdSimplex.map φ) z) ∈ A ↔ _
      refine ⟨fun hz ↦ ⟨hz, ?_⟩, fun hz ↦ hz.1⟩
      let u := toTop.map (SSet.stdSimplex.map φ) z
      refine ⟨⦋d⦌.toTopHomeo u, ?_⟩
      have hu : realizationPoint (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) (⦋d⦌.toTopHomeo u) = u := by
        apply ⦋d⦌.toTopHomeo.injective
        rw [realizationPoint_stdSimplex, Equiv.apply_symm_apply]
        exact StdSimplex.map_id _
      have hnat := realizationPoint_naturality (SSet.yonedaEquiv.symm y.val)
        (stdSimplex.objEquiv.symm (𝟙 ⦋d⦌)) (⦋d⦌.toTopHomeo u)
      rw [hu, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, S.map_id] at hnat
      exact hnat.symm
    rw [hpre]
    exact ((hA (SSet.N.mk y.val y.property)).preimage
      (toTop.map (SSet.yonedaEquiv.symm y.val)).hom.continuous).preimage
      (toTop.map (SSet.stdSimplex.map φ)).hom.continuous
  obtain ⟨M, hMfin, hMK⟩ := compact_subset_finite_cells Set.univ K E D hdisj hclosureFinite
    hweak hcover hK (Set.subset_univ _)
  let : Finite M := hMfin.to_subtype
  let A : S.Subcomplex := ⨆ s : M, Subcomplex.ofSimplex s.val.simplex
  have hAfin : A.toSSet.Finite :=
    (SSet.finite_iSup_iff (fun s : M ↦ Subcomplex.ofSimplex s.val.simplex)).mpr
      (fun _ ↦ inferInstance)
  refine ⟨A, hAfin, ?_⟩
  intro z hz
  have hzm := hMK hz
  simp only [Set.mem_iUnion] at hzm
  obtain ⟨s, hsM, w, rfl⟩ := hzm
  have hsA : s.simplex ∈ A.obj (op ⦋s.dim⦌) :=
    le_iSup (fun r : M ↦ Subcomplex.ofSimplex r.val.simplex) ⟨s, hsM⟩ (op ⦋s.dim⦌)
      (Subcomplex.mem_ofSimplex_obj s.simplex)
  refine ⟨realizationPoint (X := A.toSSet) ⟨s.simplex, hsA⟩ w.val, ?_⟩
  exact realizationPoint_naturality A.ι ⟨s.simplex, hsA⟩ w.val

/-- The union of two finite subcomplexes is finite. -/
theorem finite_sup_subcomplex {S : SSet.{u}} {A B : S.Subcomplex}
    [A.toSSet.Finite] [B.toSSet.Finite] : (A ⊔ B : S.Subcomplex).toSSet.Finite := by
  let f : Bool → S.Subcomplex := fun b ↦ if b then A else B
  have hEq : A ⊔ B = ⨆ b : Bool, f b := by
    apply le_antisymm
    · exact sup_le (le_iSup f true) (le_iSup f false)
    · exact iSup_le fun b ↦ by cases b <;> simp [f]
  rw [hEq]
  exact (SSet.finite_iSup_iff f).mpr fun b ↦ by cases b <;> dsimp [f] <;> infer_instance

end RealizationFiniteSubcomplex

/-! ### Section 2: Closed quotient restriction and thin realization closed pullback -/

section ClosedQuotientKernel

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- Exact preimage/image identity for restricting a map to the preimage of a subset.
Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
theorem preimage_image_restrict {f : X → Y} (s : Set Y) (A : Set s) :
    (Subtype.val : (f ⁻¹' s : Set X) → X) '' ((s.restrictPreimage f) ⁻¹' A) =
      f ⁻¹' ((Subtype.val : s → Y) '' A) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨s.restrictPreimage f y, hy, rfl⟩
  · rintro ⟨y, hy, he⟩
    have hx : f x ∈ s := he ▸ y.property
    let x' : (f ⁻¹' s : Set X) := ⟨x, hx⟩
    have hh : s.restrictPreimage f x' = y := Subtype.ext he.symm
    refine ⟨x', ?_, rfl⟩
    change s.restrictPreimage f x' ∈ A
    rwa [hh]

/-- Restricting a quotient map to the preimage of a closed subspace yields a quotient
map onto that closed subspace. Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
theorem isQuotientMap_restrictPreimage_of_isClosed {f : X → Y} (hf : IsQuotientMap f)
    {s : Set Y} (hs : IsClosed s) : IsQuotientMap (s.restrictPreimage f) := by
  refine (isQuotientMap_iff_isClosed (f := s.restrictPreimage f)).2
    ⟨hf.surjective.restrictPreimage s, ?_⟩
  intro A
  rw [hs.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    (hs.preimage hf.continuous).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed,
    preimage_image_restrict]
  exact (isQuotientMap_iff_isClosed.mp hf).2 _

/-- Continuity descent along the restriction of a quotient map to a closed subspace.
Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
theorem continuous_desc_closed {Z : Type w} [TopologicalSpace Z] {f : X → Y}
    (hf : IsQuotientMap f) {s : Set Y} (hs : IsClosed s)
    (g : s → Z) (hg : Continuous (g ∘ s.restrictPreimage f)) : Continuous g :=
  (isQuotientMap_restrictPreimage_of_isClosed hf hs).continuous_iff.mpr hg

/-- Homeomorphism identifying the preimage subspace `f ⁻¹' s` with the topological
pullback `{p : X × s // f p.1 = p.2.val}`, retaining both original projections.
Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
@[expose] def restrictedPullbackHomeomorph {f : X → Y} (hf : Continuous f) (s : Set Y) :
    (f ⁻¹' s : Set X) ≃ₜ {p : X × s // f p.1 = p.2.val} where
  toFun x := ⟨(x.val, s.restrictPreimage f x), rfl⟩
  invFun p := ⟨p.val.1, show f p.val.1 ∈ s from p.property.symm ▸ p.val.2.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext p.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · exact continuous_subtype_val
    · exact (hf.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val

theorem restrictedPullbackHomeomorph_fst {f : X → Y} (hf : Continuous f) (s : Set Y)
    (x : (f ⁻¹' s : Set X)) :
    ((restrictedPullbackHomeomorph hf s x).val).1 = x.val := rfl

theorem restrictedPullbackHomeomorph_snd {f : X → Y} (hf : Continuous f) (s : Set Y)
    (x : (f ⁻¹' s : Set X)) :
    ((restrictedPullbackHomeomorph hf s x).val).2 = s.restrictPreimage f x := rfl

end ClosedQuotientKernel

section ChartMembership

/-- Every epimorphism in `SimplexCategory` admits a section. -/
private theorem exists_section_of_epi {m d : SimplexCategory} (φ : m ⟶ d) [Epi φ] :
    ∃ sec : d ⟶ m, sec ≫ φ = 𝟙 d := by
  classical
  have hsurj : Function.Surjective φ.toOrderHom := SimplexCategory.epi_iff_surjective.mp inferInstance
  have hne : ∀ j : Fin (d.len + 1), (Finset.univ.filter (fun i ↦ φ.toOrderHom i = j)).Nonempty := by
    intro j
    obtain ⟨i, hi⟩ := hsurj j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let f : Fin (d.len + 1) → Fin (m.len + 1) :=
    fun j ↦ (Finset.univ.filter (fun i ↦ φ.toOrderHom i = j)).min' (hne j)
  have hf_eq (j : Fin (d.len + 1)) : φ.toOrderHom (f j) = j :=
    (Finset.mem_filter.mp (Finset.min'_mem _ (hne j))).2
  have hf_mono : Monotone f := by
    intro a b hab
    by_contra hlt
    have hgt : f b < f a := lt_of_not_ge hlt
    have hle := φ.toOrderHom.monotone hgt.le
    rw [hf_eq a, hf_eq b] at hle
    have heq : a = b := le_antisymm hab hle
    subst heq
    exact lt_irrefl _ hgt
  refine ⟨SimplexCategory.Hom.mk ⟨f, hf_mono⟩, ?_⟩
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  exact hf_eq j

/-- A nondegenerate simplex in a subcomplex `A : S.Subcomplex` remains nondegenerate
in the ambient simplicial set `S`. -/
private theorem subcomplex_nonDegenerate_val {S : SSet.{u}} (A : S.Subcomplex) {d : ℕ}
    (a : A.toSSet.nonDegenerate d) : a.val.val ∈ S.nonDegenerate d := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate]
  intro hdeg
  rw [SSet.mem_degenerate_iff] at hdeg
  obtain ⟨m, hm, φ, hφ, y, hy⟩ := hdeg
  have : Epi φ := hφ
  obtain ⟨sec, hsec⟩ := exists_section_of_epi φ
  have hyA : y ∈ A.obj (op ⦋m⦌) := by
    have h1 : S.map sec.op a.val.val = y := by
      rw [← hy, ← Functor.map_comp_apply, ← op_comp, hsec, op_id, S.map_id]
      rfl
    rw [← h1]
    exact A.map sec.op a.val.property
  have hdegA : a.val ∈ A.toSSet.degenerate d := by
    rw [SSet.mem_degenerate_iff]
    refine ⟨m, hm, φ, hφ, ⟨y, hyA⟩, Subtype.ext hy⟩
  have hnd := a.property
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate] at hnd
  exact hnd hdegA

/-- Exact chart-membership criterion for a realized simplicial subcomplex:
`realizationPoint x w` lies in `Set.range (toTop.map A.ι)` if and only if the face
of `x` on the positive-weight support of `w` belongs to `A`. -/
theorem realizationPoint_mem_range_subcomplex_iff {S : SSet.{u}} (A : S.Subcomplex)
    {n : ℕ} (x : S _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    realizationPoint x w ∈ Set.range (toTop.map A.ι) ↔
      S.map (finsetEnum w.weights.support w.support_weights_nonempty).op x ∈
        A.obj (op ⦋w.weights.support.card - 1⦌) := by
  let I := w.weights.support
  have hI : I.Nonempty := w.support_weights_nonempty
  let ι := finsetEnum I hI
  let w' : PositiveBarycentric (I.card - 1) :=
    ⟨restrictWeights I hI w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj),
      restrictWeights_positive_support w⟩
  have hw' : w'.val.map ι.toOrderHom = w :=
    map_restrictWeights I hI w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨a, v, rfl⟩ := exists_positive_realizationPoint A.toSSet z
    rw [realizationPoint_naturality] at hz
    obtain ⟨d, φ, hφ, s, hs⟩ := S.exists_nonDegenerate (S.map ι.op x)
    have : Epi φ := hφ
    let w'' : PositiveBarycentric d := ⟨w'.val.map φ.toOrderHom, map_positive_of_epi φ w'⟩
    have hz' : realizationPoint a.simplex.val v.val = realizationPoint s.val w''.val := by
      calc
        realizationPoint a.simplex.val v.val = realizationPoint x w := hz
        _ = realizationPoint (S.map ι.op x) w'.val := by
            rw [realizationPoint_map ι, hw']
        _ = realizationPoint (S.map φ.op s.val) w'.val := by rw [hs]
        _ = realizationPoint s.val w''.val := realizationPoint_map φ s.val w'.val
    have haND : a.simplex.val ∈ S.nonDegenerate a.dim :=
      subcomplex_nonDegenerate_val A ⟨a.simplex, a.nonDegenerate⟩
    have hbij := (bijective_positive_realizationPoint S).1
      (a₁ := (⟨SSet.N.mk a.simplex.val haND, v⟩ : Σ r : S.N, PositiveBarycentric r.dim))
      (a₂ := ⟨SSet.N.mk s.val s.property, w''⟩) hz'
    have hN : SSet.N.mk a.simplex.val haND = SSet.N.mk s.val s.property :=
      congrArg Sigma.fst hbij
    have hSig : (⟨a.dim, a.simplex.val⟩ : Σ r, S _⦋r⦌) = ⟨d, s.val⟩ :=
      congrArg (fun r : S.N ↦ (⟨r.dim, r.simplex⟩ : Σ r, S _⦋r⦌)) hN
    have hsA : s.val ∈ A.obj (op ⦋d⦌) := by
      obtain ⟨da, sa, rfl⟩ := a.mk_surjective
      dsimp only [SSet.N.mk] at hSig
      obtain ⟨rfl, hEq⟩ := Sigma.mk.inj hSig
      exact (eq_of_heq hEq) ▸ sa.val.property
    rw [hs]
    exact A.map φ.op hsA
  · intro hA
    refine ⟨realizationPoint (X := A.toSSet) ⟨S.map ι.op x, hA⟩ w'.val, ?_⟩
    rw [realizationPoint_naturality]
    change realizationPoint (S.map ι.op x) w'.val = realizationPoint x w
    rw [realizationPoint_map ι, hw']

end ChartMembership

section ThinRealization

/-- Raw chart space `⨿_n E_n × |Δ^n|` for the thin topological realization of a
simplicial space `E : SimplicialObject TopCat`. -/
abbrev ThinRealizationChart (E : SimplicialObject TopCat.{u}) : Type u :=
  Σ n : SimplexCategory, (E.obj (op n)) × StdSimplex ℝ (Fin (n.len + 1))

/-- Generating relation for the thin topological realization of a simplicial space. -/
inductive ThinRealizationStep (E : SimplicialObject TopCat.{u}) :
    ThinRealizationChart E → ThinRealizationChart E → Prop where
  | rel {m n : SimplexCategory} (θ : m ⟶ n) (e : E.obj (op n))
      (w : StdSimplex ℝ (Fin (m.len + 1))) :
      ThinRealizationStep E ⟨m, E.map θ.op e, w⟩ ⟨n, e, w.map θ.toOrderHom⟩

/-- Equivalence relation generating the thin topological realization of `E`. -/
@[expose] def thinRealizationSetoid (E : SimplicialObject TopCat.{u}) :
    Setoid (ThinRealizationChart E) :=
  ⟨Relation.EqvGen (ThinRealizationStep E), Relation.EqvGen.is_equivalence _⟩

/-- The ordinary thin topological realization `|E|` of a simplicial space `E`,
carrying the quotient topology from `⨿_n E_n × |Δ^n|`. -/
@[expose] def ThinRealization (E : SimplicialObject TopCat.{u}) : Type u :=
  Quotient (thinRealizationSetoid E)

instance (E : SimplicialObject TopCat.{u}) : TopologicalSpace (ThinRealization E) :=
  inferInstanceAs (TopologicalSpace (Quotient (thinRealizationSetoid E)))

/-- The canonical quotient projection from the chart space onto `ThinRealization E`. -/
@[expose] def thinRealizationMk (E : SimplicialObject TopCat.{u}) :
    ThinRealizationChart E → ThinRealization E :=
  Quotient.mk (thinRealizationSetoid E)

theorem isQuotientMap_thinRealizationMk (E : SimplicialObject TopCat.{u}) :
    IsQuotientMap (thinRealizationMk E) :=
  isQuotientMap_quotient_mk'

theorem continuous_thinRealizationMk (E : SimplicialObject TopCat.{u}) :
    Continuous (thinRealizationMk E) :=
  (isQuotientMap_thinRealizationMk E).continuous

theorem thinRealizationMk_rel (E : SimplicialObject TopCat.{u})
    {m n : SimplexCategory} (θ : m ⟶ n) (e : E.obj (op n))
    (w : StdSimplex ℝ (Fin (m.len + 1))) :
    thinRealizationMk E ⟨m, E.map θ.op e, w⟩ = thinRealizationMk E ⟨n, e, w.map θ.toOrderHom⟩ :=
  Quotient.sound (Relation.EqvGen.rel _ _ (ThinRealizationStep.rel θ e w))

/-- Universal property for continuous maps out of `ThinRealization E`. -/
@[expose] def thinRealizationDesc {E : SimplicialObject TopCat.{u}}
    {Z : Type v} [TopologicalSpace Z]
    (f : ThinRealizationChart E → Z) (hf : Continuous f)
    (hrel : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (e : E.obj (op n))
      (w : StdSimplex ℝ (Fin (m.len + 1))),
      f ⟨m, E.map θ.op e, w⟩ = f ⟨n, e, w.map θ.toOrderHom⟩) :
    C(ThinRealization E, Z) where
  toFun := Quotient.lift f (fun _ _ h ↦ by
    induction h with
    | rel _ _ hr => cases hr; exact hrel _ _ _
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂)
  continuous_toFun := continuous_quot_lift _ hf

@[simp] theorem thinRealizationDesc_mk {E : SimplicialObject TopCat.{u}}
    {Z : Type v} [TopologicalSpace Z]
    (f : ThinRealizationChart E → Z) (hf : Continuous f)
    (hrel : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (e : E.obj (op n))
      (w : StdSimplex ℝ (Fin (m.len + 1))),
      f ⟨m, E.map θ.op e, w⟩ = f ⟨n, e, w.map θ.toOrderHom⟩)
    (c : ThinRealizationChart E) :
    thinRealizationDesc f hf hrel (thinRealizationMk E c) = f c := rfl

/-- Functoriality of `ThinRealization` on morphisms of simplicial spaces. -/
@[expose] def thinRealizationMap {E F : SimplicialObject TopCat.{u}} (φ : E ⟶ F) :
    C(ThinRealization E, ThinRealization F) :=
  thinRealizationDesc
    (fun c ↦ thinRealizationMk F ⟨c.1, φ.app (op c.1) c.2.1, c.2.2⟩)
    ((continuous_thinRealizationMk F).comp (continuous_sigma fun n ↦
      continuous_sigmaMk.comp (((φ.app (op n)).hom.continuous.comp continuous_fst).prodMk
        continuous_snd)))
    (fun θ e w ↦ by
      have hnat : φ.app (op _) (E.map θ.op e) = F.map θ.op (φ.app (op _) e) :=
        ConcreteCategory.congr_hom (φ.naturality θ.op) e
      rw [hnat]
      exact thinRealizationMk_rel F θ (φ.app (op _) e) w)

@[simp] theorem thinRealizationMap_mk {E F : SimplicialObject TopCat.{u}} (φ : E ⟶ F)
    (c : ThinRealizationChart E) :
    thinRealizationMap φ (thinRealizationMk E c) =
      thinRealizationMk F ⟨c.1, φ.app (op c.1) c.2.1, c.2.2⟩ := rfl

@[simp] theorem thinRealizationMap_id (E : SimplicialObject TopCat.{u}) :
    thinRealizationMap (𝟙 E) = ContinuousMap.id (ThinRealization E) := by
  ext z
  induction z using Quotient.inductionOn with
  | h c => rfl

theorem thinRealizationMap_comp {E F G : SimplicialObject TopCat.{u}}
    (φ : E ⟶ F) (ψ : F ⟶ G) :
    thinRealizationMap (φ ≫ ψ) = (thinRealizationMap ψ).comp (thinRealizationMap φ) := by
  ext z
  induction z using Quotient.inductionOn with
  | h c => rfl

/-- Canonical homeomorphism identifying `ThinRealization (K ⋙ TopCat.discrete)` with
the ordinary geometric realization `|K|` of a simplicial set `K`. -/
def thinRealizationDiscreteHomeomorph (K : SSet.{u}) :
    ThinRealization (K ⋙ TopCat.discrete) ≃ₜ |K| := by
  let T : TopCat.{u} := TopCat.of (ThinRealization (K ⋙ TopCat.discrete))
  let toFun : C(ThinRealization (K ⋙ TopCat.discrete), |K|) :=
    thinRealizationDesc
      (fun c ↦ realizationPoint (X := K) c.2.1 c.2.2)
      (continuous_sigma fun n ↦ by
        have : DiscreteTopology ((K ⋙ TopCat.discrete).obj (op n)) := ⟨rfl⟩
        exact continuous_prod_of_discrete_left.mpr fun x ↦ continuous_realizationPoint x)
      (fun θ x w ↦ realizationPoint_map θ x w)
  let chartMap (n : SimplexCategory) (x : K.obj (op n)) :
      C(StdSimplex ℝ (Fin (n.len + 1)), T) :=
    ⟨fun w ↦ thinRealizationMk (K ⋙ TopCat.discrete) ⟨n, x, w⟩,
      (continuous_thinRealizationMk _).comp
        (continuous_sigmaMk.comp (continuous_const.prodMk continuous_id))⟩
  let sing : K ⟶ TopCat.toSSet.obj T :=
    { app := fun n ↦ ↾fun x ↦ (TopCat.toSSetObjEquiv T n).symm (chartMap n.unop x)
      naturality := by
        rintro ⟨m⟩ ⟨n⟩ ⟨f⟩
        apply ConcreteCategory.hom_ext
        intro x
        apply (TopCat.toSSetObjEquiv T (op n)).injective
        apply ContinuousMap.ext
        intro w
        have h := TopCat.toSSetObjEquiv_naturality_apply (X := T) f
          ((TopCat.toSSetObjEquiv T (op m)).symm (chartMap m x)) w
        change TopCat.toSSetObjEquiv T (op n)
            ((TopCat.toSSetObjEquiv T (op n)).symm (chartMap n (K.map f.op x))) w =
          TopCat.toSSetObjEquiv T (op n) ((TopCat.toSSet.obj T).map f.op
            ((TopCat.toSSetObjEquiv T (op m)).symm (chartMap m x))) w
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
        exact thinRealizationMk_rel (K ⋙ TopCat.discrete) f x w }
  let invFun : |K| ⟶ T := (sSetTopAdj.homEquiv K T).symm sing
  have hinv_pt : ∀ {d : ℕ} (x : K _⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))),
      invFun (realizationPoint x w) = thinRealizationMk (K ⋙ TopCat.discrete) ⟨⦋d⦌, x, w⟩ := by
    intro d x w
    rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
    change TopCat.toSSetObjEquiv T (op ⦋d⦌)
      ((TopCat.toSSetObjEquiv T (op ⦋d⦌)).symm (chartMap ⦋d⦌ x)) w = _
    rw [Equiv.apply_symm_apply]
    rfl
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun z ↦ by
        induction z using Quotient.inductionOn with
        | h c =>
          rcases c with ⟨⟨d⟩, x, w⟩
          exact hinv_pt x w
      right_inv := fun z ↦ by
        obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
        rw [hinv_pt]
        rfl
      continuous_toFun := toFun.continuous
      continuous_invFun := invFun.hom.continuous }

@[simp] theorem thinRealizationDiscreteHomeomorph_mk (K : SSet.{u})
    (c : ThinRealizationChart (K ⋙ TopCat.discrete)) :
    thinRealizationDiscreteHomeomorph K (thinRealizationMk (K ⋙ TopCat.discrete) c) =
      realizationPoint (X := K) c.2.1 c.2.2 := by
  unfold thinRealizationDiscreteHomeomorph
  rfl

theorem thinRealizationDiscreteHomeomorph_naturality {K L : SSet.{u}} (f : K ⟶ L)
    (z : ThinRealization (K ⋙ TopCat.discrete)) :
    toTop.map f (thinRealizationDiscreteHomeomorph K z) =
      thinRealizationDiscreteHomeomorph L
        (thinRealizationMap (Functor.whiskerRight f TopCat.discrete) z) := by
  induction z using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨⟨d⟩, x, w⟩
    exact realizationPoint_naturality f x w

/-- Label projection `|E| → |K|` induced by `π : E ⟶ K ⋙ TopCat.discrete`. -/
def thinRealizationLabel {E : SimplicialObject TopCat.{u}} {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) : C(ThinRealization E, |K|) :=
  ⟨(thinRealizationDiscreteHomeomorph K) ∘ (thinRealizationMap π),
    (thinRealizationDiscreteHomeomorph K).continuous.comp (thinRealizationMap π).continuous⟩

@[simp] theorem thinRealizationLabel_mk {E : SimplicialObject TopCat.{u}} {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (c : ThinRealizationChart E) :
    thinRealizationLabel π (thinRealizationMk E c) =
      realizationPoint (X := K) (π.app (op c.1) c.2.1) c.2.2 := by
  change thinRealizationDiscreteHomeomorph K (thinRealizationMap π (thinRealizationMk E c)) = _
  rw [thinRealizationMap_mk, thinRealizationDiscreteHomeomorph_mk]

/-- The degreewise clopen subspace `E_L` of a labeled simplicial space `π : E ⟶ K ⋙ disc`
lying over a simplicial subcomplex `L : K.Subcomplex`. -/
@[expose] def labeledSubspace (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) : SimplicialObject TopCat.{u} where
  obj n := TopCat.of {e : E.obj n // π.app n e ∈ L.obj n}
  map {m n} f := TopCat.ofHom
    (X := TopCat.of {e : E.obj m // π.app m e ∈ L.obj m})
    (Y := TopCat.of {e : E.obj n // π.app n e ∈ L.obj n})
    ⟨fun e ↦ ⟨E.map f e.val, by
        have hnat := ConcreteCategory.congr_hom (π.naturality f) e.val
        change π.app n (E.map f e.val) = K.map f (π.app m e.val) at hnat
        rw [hnat]
        exact L.map f e.property⟩,
      ((E.map f).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  map_id n :=
    TopCat.Hom.ext (ContinuousMap.ext fun e ↦ Subtype.ext (ConcreteCategory.congr_hom (E.map_id n) e.val))
  map_comp {l m n} f g :=
    TopCat.Hom.ext (ContinuousMap.ext fun e ↦ Subtype.ext (ConcreteCategory.congr_hom (E.map_comp f g) e.val))

/-- Inclusion of the labeled subcomplex subspace `E_L ⟶ E`. -/
@[expose] def labeledSubspaceIncl (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    labeledSubspace E π L ⟶ E where
  app n := TopCat.ofHom
    (X := (labeledSubspace E π L).obj n) (Y := E.obj n)
    ⟨Subtype.val, continuous_subtype_val⟩
  naturality _ _ _ := TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Label projection `E_L ⟶ L ⋙ TopCat.discrete` on the labeled subcomplex subspace. -/
@[expose] def labeledSubspaceLabel (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    labeledSubspace E π L ⟶ L.toSSet ⋙ TopCat.discrete where
  app n := TopCat.ofHom
    (X := (labeledSubspace E π L).obj n) (Y := (L.toSSet ⋙ TopCat.discrete).obj n)
    ⟨(fun e : (labeledSubspace E π L).obj n ↦
        (⟨π.app n e.val, e.property⟩ : (L.toSSet ⋙ TopCat.discrete).obj n)),
      by
        have hdiscK : DiscreteTopology ((K ⋙ TopCat.discrete).obj n) := ⟨rfl⟩
        have hcont : Continuous (fun e : (labeledSubspace E π L).obj n ↦
            (π.app n e.val : (K ⋙ TopCat.discrete).obj n)) :=
          (π.app n).hom.continuous.comp continuous_subtype_val
        refine continuous_def.mpr fun U _ ↦ ?_
        let V : Set ((K ⋙ TopCat.discrete).obj n) :=
          Subtype.val '' (U : Set (L.toSSet.obj n))
        convert (isOpen_discrete V).preimage hcont using 1
        ext e
        simp only [Set.mem_preimage, V]
        constructor
        · intro h
          exact ⟨⟨π.app n e.val, e.property⟩, h, rfl⟩
        · rintro ⟨⟨s, hs⟩, h, he⟩
          have hsub : (⟨s, hs⟩ : L.toSSet.obj n) = ⟨π.app n e.val, e.property⟩ := Subtype.ext he
          change (⟨π.app n e.val, e.property⟩ : L.toSSet.obj n) ∈ U
          exact hsub ▸ h⟩
  naturality m n f :=
    TopCat.Hom.ext (ContinuousMap.ext fun e ↦ Subtype.ext (ConcreteCategory.congr_hom (π.naturality f) e.val))

theorem thinRealizationLabel_labeledSubspaceIncl (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    (z : ThinRealization (labeledSubspace E π L)) :
    thinRealizationLabel π (thinRealizationMap (labeledSubspaceIncl E π L) z) =
      toTop.map L.ι (thinRealizationLabel (labeledSubspaceLabel E π L) z) := by
  induction z using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨⟨d⟩, e, w⟩
    change thinRealizationLabel π (thinRealizationMap (labeledSubspaceIncl E π L)
        (thinRealizationMk (labeledSubspace E π L) ⟨⦋d⦌, e, w⟩)) =
      toTop.map L.ι (thinRealizationLabel (labeledSubspaceLabel E π L)
        (thinRealizationMk (labeledSubspace E π L) ⟨⦋d⦌, e, w⟩))
    rw [thinRealizationMap_mk, thinRealizationLabel_mk, thinRealizationLabel_mk]
    exact (realizationPoint_naturality L.ι ⟨π.app (op ⦋d⦌) e.val, e.property⟩ w).symm

/-- For `J ⊆ I ⊆ Fin (n + 1)` both nonempty, the monotone inclusion
`⦋J.card - 1⦌ ⟶ ⦋I.card - 1⦌` commuting with `finsetEnum`. -/
private def finsetEnumSub {n : ℕ} {J I : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I) :
    ⦋J.card - 1⦌ ⟶ ⦋I.card - 1⦌ :=
  let eJ := J.orderIsoOfFin (finsetEnum_card_eq J hJ)
  let eI := I.orderIsoOfFin (finsetEnum_card_eq I hI)
  SimplexCategory.Hom.mk ⟨fun k ↦ eI.symm ⟨(eJ k).val, hJI (eJ k).property⟩,
    fun _ _ h ↦ eI.symm.monotone (Subtype.mk_le_mk.mpr (eJ.monotone h))⟩

private theorem finsetEnumSub_comp {n : ℕ} {J I : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I) :
    finsetEnumSub hJ hI hJI ≫ finsetEnum I hI = finsetEnum J hJ := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  unfold finsetEnumSub finsetEnum
  exact congrArg Subtype.val ((I.orderIsoOfFin (finsetEnum_card_eq I hI)).apply_symm_apply _)

private theorem restrictWeights_map_finsetEnumSub {n : ℕ} {J I : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (hI : I.Nonempty) (hJI : J ⊆ I)
    (w : StdSimplex ℝ (Fin (n + 1))) (hwJ : ∀ j, w.weights j ≠ 0 → j ∈ J) :
    (restrictWeights J hJ w hwJ).map (finsetEnumSub hJ hI hJI).toOrderHom =
      restrictWeights I hI w (fun j hj ↦ hJI (hwJ j hj)) := by
  apply StdSimplex.ext
  have hinj : Function.Injective (finsetEnum I hI).toOrderHom := finsetEnum_injective I hI
  have hmap : ((restrictWeights J hJ w hwJ).map (finsetEnumSub hJ hI hJI).toOrderHom).map
      (finsetEnum I hI).toOrderHom =
      (restrictWeights I hI w (fun j hj ↦ hJI (hwJ j hj))).map (finsetEnum I hI).toOrderHom := by
    rw [StdSimplex.map_map]
    change (restrictWeights J hJ w hwJ).map
      (⇑(finsetEnum I hI).toOrderHom ∘ ⇑(finsetEnumSub hJ hI hJI).toOrderHom) = _
    have hc : (⇑(finsetEnum I hI).toOrderHom ∘ ⇑(finsetEnumSub hJ hI hJI).toOrderHom) =
        ⇑(finsetEnum J hJ).toOrderHom := by
      funext k
      exact congrArg (fun f : ⦋J.card - 1⦌ ⟶ ⦋n⦌ ↦ f.toOrderHom k) (finsetEnumSub_comp hJ hI hJI)
    rw [hc, map_restrictWeights, map_restrictWeights]
  ext k
  have hk := congrArg (fun v : StdSimplex ℝ (Fin (n + 1)) ↦
    v.weights ((finsetEnum I hI).toOrderHom k)) hmap
  dsimp only at hk
  rw [StdSimplex.weights_map (finsetEnum I hI).toOrderHom,
    StdSimplex.weights_map (finsetEnum I hI).toOrderHom,
    Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj] at hk
  exact hk

/-- Support-restriction inverse map on charts of `ThinRealization E` whose label lies
in `Set.range (toTop.map L.ι)`. -/
private def thinRealizationSubInvChart (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    (c : (thinRealizationMk E ⁻¹'
      ((thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)) : Set (ThinRealizationChart E))) :
    ThinRealization (labeledSubspace E π L) :=
  let n := c.val.1
  let e := c.val.2.1
  let w := c.val.2.2
  let J := w.weights.support
  have hJ : J.Nonempty := w.support_weights_nonempty
  have hmem : K.map (finsetEnum J hJ).op (π.app (op n) e) ∈ L.obj (op ⦋J.card - 1⦌) := by
    have hc : realizationPoint (X := K) (π.app (op n) e) w ∈ Set.range (toTop.map L.ι) := by
      have h := c.property
      rw [Set.mem_preimage, Set.mem_preimage, thinRealizationLabel_mk] at h
      exact h
    exact (realizationPoint_mem_range_subcomplex_iff L (π.app (op n) e) w).mp hc
  have hmemE : π.app (op ⦋J.card - 1⦌) (E.map (finsetEnum J hJ).op e) ∈ L.obj (op ⦋J.card - 1⦌) := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (finsetEnum J hJ).op) e
    change π.app (op ⦋J.card - 1⦌) (E.map (finsetEnum J hJ).op e) =
      K.map (finsetEnum J hJ).op (π.app (op n) e) at hnat
    rwa [hnat]
  let e' : (labeledSubspace E π L).obj (op ⦋J.card - 1⦌) := ⟨E.map (finsetEnum J hJ).op e, hmemE⟩
  let w' := restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)
  thinRealizationMk (labeledSubspace E π L) ⟨⦋J.card - 1⦌, e', w'⟩

private theorem thinRealizationSubInvChart_eq_of_face (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    {n : SimplexCategory} (e : E.obj (op n)) (w : StdSimplex ℝ (Fin (n.len + 1)))
    (hc : thinRealizationMk E ⟨n, e, w⟩ ∈ (thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι))
    (I : Finset (Fin (n.len + 1))) (hI : I.Nonempty)
    (hwI : ∀ j, w.weights j ≠ 0 → j ∈ I)
    (hIL : K.map (finsetEnum I hI).op (π.app (op n) e) ∈ L.obj (op ⦋I.card - 1⦌)) :
    thinRealizationSubInvChart E π L ⟨⟨n, e, w⟩, hc⟩ =
      thinRealizationMk (labeledSubspace E π L)
        ⟨⦋I.card - 1⦌,
          ⟨E.map (finsetEnum I hI).op e, by
            have hnat := ConcreteCategory.congr_hom (π.naturality (finsetEnum I hI).op) e
            change π.app _ (E.map (finsetEnum I hI).op e) = K.map (finsetEnum I hI).op (π.app _ e) at hnat
            rwa [hnat]⟩,
          restrictWeights I hI w hwI⟩ := by
  let J := w.weights.support
  have hJ : J.Nonempty := w.support_weights_nonempty
  have hJI : J ⊆ I := fun j hj ↦ hwI j (Finsupp.mem_support_iff.mp hj)
  let θ := finsetEnumSub hJ hI hJI
  have hrel := thinRealizationMk_rel (labeledSubspace E π L) θ
    ⟨E.map (finsetEnum I hI).op e, by
      have hnat := ConcreteCategory.congr_hom (π.naturality (finsetEnum I hI).op) e
      change π.app _ (E.map (finsetEnum I hI).op e) = K.map (finsetEnum I hI).op (π.app _ e) at hnat
      rwa [hnat]⟩
    (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj))
  rw [restrictWeights_map_finsetEnumSub hJ hI hJI w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)] at hrel
  refine Eq.trans ?_ hrel
  dsimp only [thinRealizationSubInvChart]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  apply Subtype.ext
  change E.map (finsetEnum J hJ).op e = E.map θ.op (E.map (finsetEnum I hI).op e)
  rw [← Functor.map_comp_apply, ← op_comp, finsetEnumSub_comp]

private theorem continuous_thinRealizationSubInvChart (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    Continuous (thinRealizationSubInvChart E π L) := by
  classical
  let P : Set (ThinRealization E) := (thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)
  let S_dom : Set (ThinRealizationChart E) := thinRealizationMk E ⁻¹' P
  -- Decompose S_dom into clopen charts indexed by (n, s : K.obj (op n)).
  let U : (Σ n : SimplexCategory, K.obj (op n)) → Set S_dom := fun ns ↦
    {c | ∃ h : c.val.1 = ns.1, π.app (op ns.1) (h ▸ c.val.2.1) = ns.2}
  have hU_open : ∀ ns, IsOpen (U ns) := by
    rintro ⟨n, s⟩
    let V : Set (ThinRealizationChart E) :=
      Sigma.mk n '' (Set.ofPred fun p : E.obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) ↦
        π.app (op n) p.1 = s)
    have hV_open : IsOpen V := by
      rw [isOpen_sigma_iff]
      intro m
      by_cases hmn : m = n
      · subst hmn
        have heq : Sigma.mk m ⁻¹' V =
            Set.ofPred fun p : E.obj (op m) × StdSimplex ℝ (Fin (m.len + 1)) ↦
              π.app (op m) p.1 = s := by
          ext p; simp [V]
        rw [heq]
        have : DiscreteTopology ((K ⋙ TopCat.discrete).obj (op m)) := ⟨rfl⟩
        let s' : (K ⋙ TopCat.discrete).obj (op m) := s
        exact (isOpen_discrete ({s'} : Set ((K ⋙ TopCat.discrete).obj (op m)))).preimage
          ((π.app (op m)).hom.continuous.comp continuous_fst)
      · have heq : Sigma.mk m ⁻¹' V = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, V, Set.mem_image]
          rintro ⟨q, _, hq⟩
          exact hmn (congrArg Sigma.fst hq).symm
        rw [heq]
        exact isOpen_empty
    have hpre : U ⟨n, s⟩ = Subtype.val ⁻¹' V := by
      ext ⟨⟨m, e, w⟩, hc⟩
      simp only [U, V, Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, hs⟩
        exact ⟨(e, w), hs, rfl⟩
      · rintro ⟨⟨e', w'⟩, hs, hEq⟩
        have hmn : n = m := congrArg Sigma.fst hEq
        subst hmn
        have hpe : (e', w') = (e, w) := eq_of_heq (Sigma.mk.inj hEq).2
        cases hpe
        exact ⟨rfl, hs⟩
    rw [hpre]
    exact hV_open.preimage continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro c
  let ns : Σ n : SimplexCategory, K.obj (op n) := ⟨c.val.1, π.app (op c.val.1) c.val.2.1⟩
  have hcU : c ∈ U ns := ⟨rfl, rfl⟩
  suffices hcontU : ContinuousOn (thinRealizationSubInvChart E π L) (U ns) from
    hcontU.continuousAt ((hU_open ns).mem_nhds hcU)
  rcases ns with ⟨n, s⟩
  let projChart : U ⟨n, s⟩ → E.obj (op n) × StdSimplex ℝ (Fin (n.len + 1)) := fun c ↦
    have h : c.val.val.1 = n := c.property.choose
    h ▸ c.val.val.2
  have hprojChart : Continuous projChart := by
    rw [continuous_iff_isClosed]
    intro T hT
    let W : Set (ThinRealizationChart E) := Sigma.mk n '' T
    have hW : IsClosed W := by
      rw [isClosed_sigma_iff]
      intro m
      by_cases hmn : m = n
      · subst hmn
        have he : Sigma.mk m ⁻¹' W = T := by ext p; simp [W]
        rw [he]; exact hT
      · have he : Sigma.mk m ⁻¹' W = ∅ := by
          ext p
          simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, W, Set.mem_image]
          rintro ⟨q, _, hq⟩
          exact hmn (congrArg Sigma.fst hq).symm
        rw [he]; exact isClosed_empty
    have hpre : projChart ⁻¹' T = (Subtype.val ∘ Subtype.val) ⁻¹' W := by
      ext ⟨⟨⟨m, e, w⟩, hc⟩, hmn, hs⟩
      cases hmn
      simp [projChart, W]
    rw [hpre]
    exact hW.preimage (continuous_subtype_val.comp continuous_subtype_val)
  -- On U ⟨n, s⟩, cover by finitely many closed allowed faces I ⊆ Fin (n.len + 1).
  let Allowed : Finset {I : Finset (Fin (n.len + 1)) // I.Nonempty} :=
    Finset.univ.filter fun I ↦ K.map (finsetEnum I.val I.property).op s ∈ L.obj (op ⦋I.val.card - 1⦌)
  let F : {I : Finset (Fin (n.len + 1)) // I.Nonempty} → Set (U ⟨n, s⟩) := fun I ↦
    Set.ofPred fun c : U ⟨n, s⟩ ↦ ∀ j, j ∉ I.val → ((projChart c).2.weights j : ℝ) = 0
  have hF_closed : ∀ I ∈ Allowed, IsClosed (F I) := by
    intro I _
    have hEq : F I = ⋂ (j : Fin (n.len + 1)) (_ : j ∉ I.val),
        Set.ofPred fun c : U ⟨n, s⟩ ↦ ((projChart c).2.weights j : ℝ) = 0 := by
      ext c; simp [F]
    rw [hEq]
    refine isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_
    exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ j).comp
      (continuous_snd.comp hprojChart)) continuous_const
  have hF_cover : (Set.univ : Set (U ⟨n, s⟩)) = ⋃ I ∈ Allowed, F I := by
    ext ⟨⟨⟨m, e, w⟩, hc⟩, hmn, hs⟩
    cases hmn
    simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
    let I : {I : Finset (Fin (n.len + 1)) // I.Nonempty} :=
      ⟨w.weights.support, w.support_weights_nonempty⟩
    have hIL : K.map (finsetEnum I.val I.property).op s ∈ L.obj (op ⦋I.val.card - 1⦌) := by
      have hc' : realizationPoint (X := K) (π.app (op n) e) w ∈ Set.range (toTop.map L.ι) := by
        rw [Set.mem_preimage, Set.mem_preimage, thinRealizationLabel_mk] at hc
        exact hc
      have hmem := (realizationPoint_mem_range_subcomplex_iff L (π.app (op n) e) w).mp hc'
      change K.map (finsetEnum I.val I.property).op (π.app (op n) e) ∈ L.obj _ at hmem
      rwa [show π.app (op n) e = s from hs] at hmem
    refine ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIL⟩, ?_⟩
    intro j hj
    exact Finsupp.notMem_support_iff.mp hj
  rw [continuousOn_iff_continuous_domRestrict]
  -- Continuity of the restricted map on U ⟨n, s⟩ via finite closed cover F I (I ∈ Allowed).
  rw [continuous_iff_isClosed]
  intro Z hZ
  have hdecomp : (U ⟨n, s⟩).domRestrict (thinRealizationSubInvChart E π L) ⁻¹' Z =
      ⋃ I ∈ Allowed, (F I ∩ ((U ⟨n, s⟩).domRestrict (thinRealizationSubInvChart E π L) ⁻¹' Z)) := by
    ext c
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hc
      have hmem : c ∈ ⋃ I ∈ Allowed, F I := hF_cover ▸ Set.mem_univ c
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨I, hI, hcI⟩ := hmem
      exact ⟨I, hI, hcI, hc⟩
    · rintro ⟨_, _, _, hc⟩; exact hc
  rw [hdecomp]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet Allowed) fun I hI ↦ ?_
  have hIL : K.map (finsetEnum I.val I.property).op s ∈ L.obj (op ⦋I.val.card - 1⦌) :=
    (Finset.mem_filter.mp hI).2
  -- Show the restricted map is continuous on the closed subset F I.
  have hcont_FI : ContinuousOn ((U ⟨n, s⟩).domRestrict (thinRealizationSubInvChart E π L)) (F I) := by
    let gI : F I → ThinRealization (labeledSubspace E π L) := fun c ↦
      let p := projChart c.val
      have hs' : π.app (op n) p.1 = s := by
        rcases c with ⟨⟨⟨⟨m, e, w⟩, hc⟩, hmn, hs''⟩, hcF⟩
        cases hmn
        exact hs''
      have hmemE : π.app (op ⦋I.val.card - 1⦌) (E.map (finsetEnum I.val I.property).op p.1) ∈
          L.obj (op ⦋I.val.card - 1⦌) := by
        have hnat := ConcreteCategory.congr_hom (π.naturality (finsetEnum I.val I.property).op) p.1
        change π.app _ (E.map (finsetEnum I.val I.property).op p.1) =
          K.map (finsetEnum I.val I.property).op (π.app _ p.1) at hnat
        rw [hnat, hs']
        exact hIL
      have hwI : ∀ j, p.2.weights j ≠ 0 → j ∈ I.val := fun j hj ↦ by
        by_contra hnot
        exact hj (c.property j hnot)
      thinRealizationMk (labeledSubspace E π L)
        ⟨⦋I.val.card - 1⦌, ⟨E.map (finsetEnum I.val I.property).op p.1, hmemE⟩,
          restrictWeights I.val I.property p.2 hwI⟩
    have hgI_cont : Continuous gI := by
      refine (continuous_thinRealizationMk _).comp (continuous_sigmaMk.comp ?_)
      refine Continuous.prodMk ?_ ?_
      · exact ((E.map (finsetEnum I.val I.property).op).hom.continuous.comp
          (continuous_fst.comp (hprojChart.comp continuous_subtype_val))).subtype_mk _
      · rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin ((I.val.card - 1) + 1))).continuous_iff]
        refine continuous_pi fun k ↦ ?_
        exact (StdSimplex.continuous_weights_apply ℝ ((finsetEnum I.val I.property).toOrderHom k)).comp
          (continuous_snd.comp (hprojChart.comp continuous_subtype_val))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hgI_cont.congr fun ⟨⟨⟨⟨m, e, w⟩, hc⟩, hmn, hs''⟩, hcF⟩ ↦ ?_
    cases hmn
    have hwI : ∀ j, w.weights j ≠ 0 → j ∈ I.val := fun j hj ↦ by
      by_contra hnot; exact hj (hcF j hnot)
    have hIL' : K.map (finsetEnum I.val I.property).op (π.app (op n) e) ∈ L.obj (op ⦋I.val.card - 1⦌) := by
      rwa [show π.app (op n) e = s from hs'']
    exact (thinRealizationSubInvChart_eq_of_face E π L e w hc I.val I.property hwI hIL').symm
  have hpre_eq : (F I ∩ ((U ⟨n, s⟩).domRestrict (thinRealizationSubInvChart E π L) ⁻¹' Z)) =
      Subtype.val '' (((F I).domRestrict ((U ⟨n, s⟩).domRestrict (thinRealizationSubInvChart E π L))) ⁻¹' Z) := by
    ext c
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · rintro ⟨hcF, hcZ⟩; exact ⟨⟨c, hcF⟩, hcZ, rfl⟩
    · rintro ⟨⟨c', hcF⟩, hcZ, rfl⟩; exact ⟨hcF, hcZ⟩
  rw [hpre_eq]
  exact (hF_closed I hI).isClosedEmbedding_subtypeVal.isClosedMap _
    (hZ.preimage (continuousOn_iff_continuous_domRestrict.mp hcont_FI))

private theorem thinRealizationSubInvChart_rel (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    {m n : SimplexCategory} (θ : m ⟶ n) (e : E.obj (op n))
    (w : StdSimplex ℝ (Fin (m.len + 1)))
    (hc₁ : thinRealizationMk E ⟨m, E.map θ.op e, w⟩ ∈
      (thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι))
    (hc₂ : thinRealizationMk E ⟨n, e, w.map θ.toOrderHom⟩ ∈
      (thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)) :
    thinRealizationSubInvChart E π L ⟨⟨m, E.map θ.op e, w⟩, hc₁⟩ =
      thinRealizationSubInvChart E π L ⟨⟨n, e, w.map θ.toOrderHom⟩, hc₂⟩ := by
  classical
  let J := w.weights.support
  have hJ : J.Nonempty := w.support_weights_nonempty
  let I := (w.map θ.toOrderHom).weights.support
  have hI : I.Nonempty := (w.map θ.toOrderHom).support_weights_nonempty
  have hIJ : I = J.image θ.toOrderHom := by
    dsimp [I, J]
    rw [StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.nonneg i)]
  let eJ := J.orderIsoOfFin (show J.card = (J.card - 1) + 1 by
    have := Finset.card_pos.mpr hJ; omega)
  let eI := I.orderIsoOfFin (show I.card = (I.card - 1) + 1 by
    have := Finset.card_pos.mpr hI; omega)
  let θ' : ⦋J.card - 1⦌ ⟶ ⦋I.card - 1⦌ :=
    SimplexCategory.Hom.mk
      ⟨fun k ↦ eI.symm ⟨θ.toOrderHom (eJ k).val, hIJ ▸ Finset.mem_image_of_mem _ (eJ k).property⟩,
       fun _ _ h ↦ eI.symm.monotone (Subtype.mk_le_mk.mpr (θ.toOrderHom.monotone (eJ.monotone h)))⟩
  have hcomm : θ' ≫ finsetEnum I hI = finsetEnum J hJ ≫ θ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    unfold θ' finsetEnum
    exact congrArg Subtype.val (eI.apply_symm_apply _)
  have hw_eq : (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)).map θ'.toOrderHom =
      restrictWeights I hI (w.map θ.toOrderHom) (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj) := by
    apply StdSimplex.ext
    have hinj : Function.Injective (finsetEnum I hI).toOrderHom := finsetEnum_injective I hI
    have hmap : ((restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)).map
        θ'.toOrderHom).map (finsetEnum I hI).toOrderHom =
        (restrictWeights I hI (w.map θ.toOrderHom) (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)).map
          (finsetEnum I hI).toOrderHom := by
      rw [StdSimplex.map_map]
      change (restrictWeights J hJ w _).map
        (⇑(finsetEnum I hI).toOrderHom ∘ ⇑θ'.toOrderHom) = _
      have hc : (⇑(finsetEnum I hI).toOrderHom ∘ ⇑θ'.toOrderHom) =
          (⇑θ.toOrderHom ∘ ⇑(finsetEnum J hJ).toOrderHom) := by
        funext k
        exact congrArg (fun f : ⦋J.card - 1⦌ ⟶ n ↦ f.toOrderHom k) hcomm
      rw [hc]
      change (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj)).map
        (fun x ↦ θ.toOrderHom ((finsetEnum J hJ).toOrderHom x)) = _
      rw [← StdSimplex.map_map (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj))
        (finsetEnum J hJ).toOrderHom θ.toOrderHom, map_restrictWeights, map_restrictWeights]
    ext k
    have hk := congrArg (fun v : StdSimplex ℝ (Fin (n.len + 1)) ↦
      v.weights ((finsetEnum I hI).toOrderHom k)) hmap
    dsimp only at hk
    rw [StdSimplex.weights_map (finsetEnum I hI).toOrderHom,
      StdSimplex.weights_map (finsetEnum I hI).toOrderHom,
      Finsupp.mapDomain_apply_of_injective hinj, Finsupp.mapDomain_apply_of_injective hinj] at hk
    exact hk
  have hmemI : π.app (op ⦋I.card - 1⦌) (E.map (finsetEnum I hI).op e) ∈ L.obj (op ⦋I.card - 1⦌) := by
    have hnat := ConcreteCategory.congr_hom (π.naturality (finsetEnum I hI).op) e
    change π.app _ (E.map (finsetEnum I hI).op e) = K.map (finsetEnum I hI).op (π.app _ e) at hnat
    rw [hnat]
    have hc₂' : realizationPoint (X := K) (π.app (op n) e) (w.map θ.toOrderHom) ∈
        Set.range (toTop.map L.ι) := by
      change thinRealizationLabel π (thinRealizationMk E ⟨n, e, w.map θ.toOrderHom⟩) ∈
        Set.range (toTop.map L.ι) at hc₂
      rwa [thinRealizationLabel_mk] at hc₂
    exact (realizationPoint_mem_range_subcomplex_iff L (π.app (op n) e) (w.map θ.toOrderHom)).mp hc₂'
  have hrel := thinRealizationMk_rel (labeledSubspace E π L) θ'
    ⟨E.map (finsetEnum I hI).op e, hmemI⟩
    (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj))
  rw [hw_eq] at hrel
  refine Eq.trans ?_ hrel
  dsimp only [thinRealizationSubInvChart]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  apply Subtype.ext
  change E.map (finsetEnum J hJ).op (E.map θ.op e) = E.map θ'.op (E.map (finsetEnum I hI).op e)
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hcomm]

/-- **Thin realization closed-pullback theorem (Step 2 of `#4073`)**:
for any simplicial space `E : SimplicialObject TopCat` labeled over `π : E ⟶ K ⋙ disc`
and any simplicial subcomplex `L : K.Subcomplex`, the canonical inclusion
`|E_L| → |E|` is a homeomorphism onto the closed label preimage
`(thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)`.
Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
def thinRealizationSubcomplexHomeomorph (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    ThinRealization (labeledSubspace E π L) ≃ₜ
      ((thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι) : Set (ThinRealization E)) := by
  let P : Set (ThinRealization E) := (thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)
  have hP_closed : IsClosed P :=
    (isClosed_range_realization_subcomplex L).preimage (thinRealizationLabel π).continuous
  let toFun : ThinRealization (labeledSubspace E π L) → P :=
    fun z ↦ ⟨thinRealizationMap (labeledSubspaceIncl E π L) z, by
      change thinRealizationLabel π (thinRealizationMap (labeledSubspaceIncl E π L) z) ∈
        Set.range (toTop.map L.ι)
      rw [thinRealizationLabel_labeledSubspaceIncl]
      exact ⟨thinRealizationLabel (labeledSubspaceLabel E π L) z, rfl⟩⟩
  have htoFun_cont : Continuous toFun :=
    (thinRealizationMap (labeledSubspaceIncl E π L)).continuous.subtype_mk _
  have hconst : ∀ c₁ c₂ : (thinRealizationMk E ⁻¹' P : Set (ThinRealizationChart E)),
      P.restrictPreimage (thinRealizationMk E) c₁ = P.restrictPreimage (thinRealizationMk E) c₂ →
        thinRealizationSubInvChart E π L c₁ = thinRealizationSubInvChart E π L c₂ := by
    intro c₁ c₂ hEq
    have hq : thinRealizationMk E c₁.val = thinRealizationMk E c₂.val := congrArg Subtype.val hEq
    have hrel : Relation.EqvGen (ThinRealizationStep E) c₁.val c₂.val := Quotient.exact hq
    have hc₁ := c₁.property
    have hc₂ := c₂.property
    suffices ∀ a b : ThinRealizationChart E, Relation.EqvGen (ThinRealizationStep E) a b →
        ∀ (ha : thinRealizationMk E a ∈ P) (hb : thinRealizationMk E b ∈ P),
          thinRealizationSubInvChart E π L ⟨a, ha⟩ = thinRealizationSubInvChart E π L ⟨b, hb⟩ from
      this c₁.val c₂.val hrel hc₁ hc₂
    intro a b h
    induction h with
    | rel a b hr =>
      intro ha hb
      cases hr with
      | rel θ e w => exact thinRealizationSubInvChart_rel E π L θ e w ha hb
    | refl _ =>
      intro ha hb; rfl
    | symm a b _ ih =>
      intro ha hb; exact (ih hb ha).symm
    | trans a b c h₁ _ ih₁ ih₂ =>
      intro ha hc
      have hq₁ : thinRealizationMk E a = thinRealizationMk E b :=
        Quotient.sound (s := thinRealizationSetoid E) h₁
      have hb : thinRealizationMk E b ∈ P := hq₁ ▸ ha
      exact (ih₁ ha hb).trans (ih₂ hb hc)
  have hsurj : Function.Surjective (P.restrictPreimage (thinRealizationMk E)) :=
    (isQuotientMap_thinRealizationMk E).surjective.restrictPreimage P
  let invFun : P → ThinRealization (labeledSubspace E π L) :=
    fun p ↦ thinRealizationSubInvChart E π L (hsurj p).choose
  have hinv_eq : ∀ c : (thinRealizationMk E ⁻¹' P : Set (ThinRealizationChart E)),
      invFun (P.restrictPreimage (thinRealizationMk E) c) = thinRealizationSubInvChart E π L c :=
    fun c ↦ hconst _ c (hsurj (P.restrictPreimage (thinRealizationMk E) c)).choose_spec
  have hinv_cont : Continuous invFun :=
    continuous_desc_closed (isQuotientMap_thinRealizationMk E) hP_closed invFun
      ((continuous_thinRealizationSubInvChart E π L).congr (fun c ↦ (hinv_eq c).symm))
  have hleft : Function.LeftInverse invFun toFun := by
    intro z
    induction z using Quotient.inductionOn with
    | h c =>
      rcases c with ⟨n, e, w⟩
      change invFun (toFun (thinRealizationMk (labeledSubspace E π L) ⟨n, e, w⟩)) =
        thinRealizationMk (labeledSubspace E π L) ⟨n, e, w⟩
      have hmem : thinRealizationMk E ⟨n, e.val, w⟩ ∈ P := by
        change thinRealizationLabel π (thinRealizationMap (labeledSubspaceIncl E π L)
          (thinRealizationMk (labeledSubspace E π L) ⟨n, e, w⟩)) ∈ Set.range (toTop.map L.ι)
        rw [thinRealizationLabel_labeledSubspaceIncl]
        exact ⟨_, rfl⟩
      have h1 : invFun (toFun (thinRealizationMk (labeledSubspace E π L) ⟨n, e, w⟩)) =
          thinRealizationSubInvChart E π L ⟨⟨n, e.val, w⟩, hmem⟩ := hinv_eq ⟨⟨n, e.val, w⟩, hmem⟩
      rw [h1]
      let J := w.weights.support
      have hJ : J.Nonempty := w.support_weights_nonempty
      have hrel := thinRealizationMk_rel (labeledSubspace E π L) (finsetEnum J hJ) e
        (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj))
      rw [map_restrictWeights] at hrel
      exact hrel
  have hright : Function.RightInverse invFun toFun := by
    intro p
    obtain ⟨⟨⟨n, e, w⟩, hc⟩, hp⟩ := hsurj p
    rw [← hp, hinv_eq]
    apply Subtype.ext
    change thinRealizationMap (labeledSubspaceIncl E π L)
      (thinRealizationSubInvChart E π L ⟨⟨n, e, w⟩, hc⟩) = thinRealizationMk E ⟨n, e, w⟩
    unfold thinRealizationSubInvChart
    rw [thinRealizationMap_mk]
    let J := w.weights.support
    have hJ : J.Nonempty := w.support_weights_nonempty
    have hrel := thinRealizationMk_rel E (finsetEnum J hJ) e
      (restrictWeights J hJ w (fun _ hj ↦ Finsupp.mem_support_iff.mpr hj))
    rw [map_restrictWeights] at hrel
    exact hrel
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      continuous_toFun := htoFun_cont
      continuous_invFun := hinv_cont }

@[simp] theorem thinRealizationSubcomplexHomeomorph_apply
    (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    (z : ThinRealization (labeledSubspace E π L)) :
    (thinRealizationSubcomplexHomeomorph E π L z).val =
      thinRealizationMap (labeledSubspaceIncl E π L) z := by
  unfold thinRealizationSubcomplexHomeomorph
  rfl

/-- The inclusion `|E_L| → |E|` over a simplicial subcomplex `L ⊆ K` is a closed
embedding. -/
theorem isClosedEmbedding_thinRealizationSubcomplex
    (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    IsClosedEmbedding (thinRealizationMap (labeledSubspaceIncl E π L)) := by
  have hP_closed : IsClosed ((thinRealizationLabel π) ⁻¹' Set.range (toTop.map L.ι)) :=
    (isClosed_range_realization_subcomplex L).preimage (thinRealizationLabel π).continuous
  have hcomp : (thinRealizationMap (labeledSubspaceIncl E π L) :
      ThinRealization (labeledSubspace E π L) → ThinRealization E) =
      Subtype.val ∘ (thinRealizationSubcomplexHomeomorph E π L) := by
    funext z
    exact (thinRealizationSubcomplexHomeomorph_apply E π L z).symm
  rw [hcomp]
  exact hP_closed.isClosedEmbedding_subtypeVal.comp
    (thinRealizationSubcomplexHomeomorph E π L).isClosedEmbedding

/-- For any simplicial subcomplex `L : K.Subcomplex`, the realized inclusion
`toTop.map L.ι : |L| → |K|` is a closed embedding. -/
theorem isClosedEmbedding_toTop_map_subcomplex {K : SSet.{u}} (L : K.Subcomplex) :
    IsClosedEmbedding (toTop.map L.ι) := by
  let E := K ⋙ TopCat.discrete
  let π : E ⟶ K ⋙ TopCat.discrete := 𝟙 E
  let e : (L.toSSet ⋙ TopCat.discrete) ≅ labeledSubspace E π L :=
    NatIso.ofComponents (fun n ↦ TopCat.isoOfHomeo
      { toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun x ↦ ⟨x.val, x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          have : DiscreteTopology ((L.toSSet ⋙ TopCat.discrete).obj n) := ⟨rfl⟩
          exact continuous_of_discreteTopology
        continuous_invFun := by
          have : DiscreteTopology (E.obj n) := ⟨rfl⟩
          have : DiscreteTopology ((labeledSubspace E π L).obj n) :=
            inferInstanceAs (DiscreteTopology {e : E.obj n // π.app n e ∈ L.obj n})
          exact continuous_of_discreteTopology }) (fun _ ↦
            TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))
  have hcomp : (toTop.map L.ι : |L.toSSet| → |K|) =
      (thinRealizationDiscreteHomeomorph K) ∘
        (thinRealizationMap (labeledSubspaceIncl E π L)) ∘
        (thinRealizationMap e.hom) ∘
        (thinRealizationDiscreteHomeomorph L.toSSet).symm := by
    funext z
    obtain ⟨d, x, w, rfl⟩ := exists_realizationPoint z
    have h1 : (thinRealizationDiscreteHomeomorph L.toSSet).symm (realizationPoint x w) =
        thinRealizationMk (L.toSSet ⋙ TopCat.discrete) ⟨⦋d⦌, x, w⟩ :=
      (thinRealizationDiscreteHomeomorph L.toSSet).symm_apply_eq.mpr rfl
    simp only [Function.comp_apply, h1, thinRealizationMap_mk]
    rw [thinRealizationDiscreteHomeomorph_mk]
    exact realizationPoint_naturality L.ι x w
  rw [hcomp]
  have he_homeo : IsClosedEmbedding (thinRealizationMap e.hom) :=
    { toIsEmbedding := Homeomorph.isEmbedding
        { toFun := thinRealizationMap e.hom
          invFun := thinRealizationMap e.inv
          left_inv := fun z ↦ by
            change ((thinRealizationMap e.inv).comp (thinRealizationMap e.hom)) z = z
            rw [← thinRealizationMap_comp, Iso.hom_inv_id, thinRealizationMap_id]; rfl
          right_inv := fun z ↦ by
            change ((thinRealizationMap e.hom).comp (thinRealizationMap e.inv)) z = z
            rw [← thinRealizationMap_comp, Iso.inv_hom_id, thinRealizationMap_id]; rfl
          continuous_toFun := (thinRealizationMap e.hom).continuous
          continuous_invFun := (thinRealizationMap e.inv).continuous }
      isClosed_range := by
        have hsurj : Function.Surjective (thinRealizationMap e.hom) := fun z ↦
          ⟨thinRealizationMap e.inv z, by
            change ((thinRealizationMap e.hom).comp (thinRealizationMap e.inv)) z = z
            rw [← thinRealizationMap_comp, Iso.inv_hom_id, thinRealizationMap_id]; rfl⟩
        rw [hsurj.range_eq]
        exact isClosed_univ }
  exact (thinRealizationDiscreteHomeomorph K).isClosedEmbedding.comp
    ((isClosedEmbedding_thinRealizationSubcomplex E π L).comp
      (he_homeo.comp (thinRealizationDiscreteHomeomorph L.toSSet).symm.isClosedEmbedding))

/-- Topological pullback homeomorphism `|E_L| ≃ₜ |E| ×_{|K|} |L|` retaining both
original projections. Adapted from `@Yonoha`, `#4073#issuecomment-8029157662`. -/
def thinRealizationSubcomplexPullbackHomeomorph
    (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex) :
    ThinRealization (labeledSubspace E π L) ≃ₜ
      {p : ThinRealization E × |L.toSSet| //
        thinRealizationLabel π p.1 = toTop.map L.ι p.2} := by
  let hEmb : |L.toSSet| ≃ₜ Set.range (toTop.map L.ι) :=
    (isClosedEmbedding_toTop_map_subcomplex L).toHomeomorph
  let hPB := restrictedPullbackHomeomorph (thinRealizationLabel π).continuous
    (Set.range (toTop.map L.ι))
  let hSwap : {p : ThinRealization E × Set.range (toTop.map L.ι) //
        thinRealizationLabel π p.1 = p.2.val} ≃ₜ
      {p : ThinRealization E × |L.toSSet| //
        thinRealizationLabel π p.1 = toTop.map L.ι p.2} :=
    { toFun := fun p ↦ ⟨(p.val.1, hEmb.symm p.val.2), by
        have h := congrArg Subtype.val (hEmb.apply_symm_apply p.val.2)
        exact p.property.trans h.symm⟩
      invFun := fun p ↦ ⟨(p.val.1, hEmb p.val.2), p.property⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext rfl (hEmb.apply_symm_apply p.val.2))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (hEmb.symm_apply_apply p.val.2))
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (hEmb.symm.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
          (fun p ↦ p.property.trans (congrArg Subtype.val (hEmb.apply_symm_apply p.val.2)).symm)
      continuous_invFun :=
        ((continuous_fst.comp continuous_subtype_val).prodMk
          (hEmb.continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk
          (fun p ↦ p.property) }
  exact ((thinRealizationSubcomplexHomeomorph E π L).trans hPB).trans hSwap

theorem thinRealizationSubcomplexPullbackHomeomorph_fst
    (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    (z : ThinRealization (labeledSubspace E π L)) :
    (thinRealizationSubcomplexPullbackHomeomorph E π L z).val.1 =
      thinRealizationMap (labeledSubspaceIncl E π L) z := by
  unfold thinRealizationSubcomplexPullbackHomeomorph
  exact thinRealizationSubcomplexHomeomorph_apply E π L z

theorem thinRealizationSubcomplexPullbackHomeomorph_snd
    (E : SimplicialObject TopCat.{u}) {K : SSet.{u}}
    (π : E ⟶ K ⋙ TopCat.discrete) (L : K.Subcomplex)
    (z : ThinRealization (labeledSubspace E π L)) :
    (thinRealizationSubcomplexPullbackHomeomorph E π L z).val.2 =
      thinRealizationLabel (labeledSubspaceLabel E π L) z := by
  apply (isClosedEmbedding_toTop_map_subcomplex L).injective
  have h1 := (thinRealizationSubcomplexPullbackHomeomorph E π L z).property
  rw [thinRealizationSubcomplexPullbackHomeomorph_fst,
    thinRealizationLabel_labeledSubspaceIncl] at h1
  exact h1.symm

end ThinRealization

/-! ### Section 3: Relative compact-open exponential law and quotient prism descent -/

section RelativeExponential

variable {A : Type u} {X : Type v} {Y : Type w} {P : Type z}
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

/-- Compact-open space of continuous maps `A → Y` over `X`. Adapted from `@Yonoha`,
`#4073#issuecomment-8030151611`. -/
abbrev OverMaps (a : C(A, X)) (p : C(Y, X)) :=
  { f : C(A, Y) // ∀ x, p (f x) = a x }

/-- Continuous parameter families `A × P → Y` over `X`. Adapted from `@Yonoha`,
`#4073#issuecomment-8030151611`. -/
abbrev Family (a : C(A, X)) (p : C(Y, X)) (P : Type z) [TopologicalSpace P] :=
  { f : C(A × P, Y) // ∀ w, p (f w) = a w.1 }

/-- Relative exponential law `Family a p P ≃ C(P, OverMaps a p)` for locally compact `A`.
Adapted from `@Yonoha`, `#4073#issuecomment-8030151611`. -/
@[expose] def relativeEquiv [LocallyCompactSpace A] (a : C(A, X)) (p : C(Y, X)) :
    Family a p P ≃ C(P, OverMaps a p) where
  toFun f :=
    ⟨fun s ↦ ⟨(f.val.comp ⟨Prod.swap, continuous_swap⟩).curry s, fun x ↦ f.property (x, s)⟩,
      (f.val.comp ⟨Prod.swap, continuous_swap⟩).curry.continuous.subtype_mk _⟩
  invFun g :=
    ⟨((⟨Subtype.val, continuous_subtype_val⟩ : C(OverMaps a p, C(A, Y))).comp g).uncurry.comp
        ⟨Prod.swap, continuous_swap⟩,
      fun s ↦ (g s.2).property s.1⟩
  left_inv _ := by apply Subtype.ext; ext _; rfl
  right_inv _ := by ext _ _; rfl

theorem relativeEquiv_apply [LocallyCompactSpace A] (a : C(A, X)) (p : C(Y, X))
    (f : Family a p P) (s : P) (x : A) :
    ((relativeEquiv a p f s).val) x = f.val (x, s) := rfl

theorem relativeEquiv_symm_apply [LocallyCompactSpace A] (a : C(A, X)) (p : C(Y, X))
    (g : C(P, OverMaps a p)) (s : P) (x : A) :
    ((relativeEquiv a p).symm g).val (x, s) = (g s).val x := rfl

/-- Relative exponential homeomorphism `Family a p P ≃ₜ C(P, OverMaps a p)` when both
`A` and `P` are locally compact. Adapted from `@Yonoha`, `#4073#issuecomment-8030151611`. -/
def relativeHomeomorph [LocallyCompactSpace A] [LocallyCompactSpace P]
    (a : C(A, X)) (p : C(Y, X)) : Family a p P ≃ₜ C(P, OverMaps a p) where
  toEquiv := relativeEquiv a p
  continuous_toFun := by
    let incl : C(OverMaps a p, C(A, Y)) := ⟨Subtype.val, continuous_subtype_val⟩
    have hi : IsInducing incl := ⟨rfl⟩
    apply (ContinuousMap.isInducing_postcomp (X := P) incl hi).continuous_iff.2
    change Continuous (fun f : Family a p P ↦ (f.val.comp ⟨Prod.swap, continuous_swap⟩).curry)
    exact ContinuousMap.continuous_curry.comp
      ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)
  continuous_invFun := by
    let incl : C(OverMaps a p, C(A, Y)) := ⟨Subtype.val, continuous_subtype_val⟩
    apply Continuous.subtype_mk
    exact (ContinuousMap.continuous_precomp ⟨Prod.swap, continuous_swap⟩).comp
      (ContinuousMap.continuous_uncurry.comp (ContinuousMap.continuous_postcomp incl))

section Naturality

variable {Q : Type t} [TopologicalSpace Q]

@[expose] def paramPrecomp (a : C(A, X)) (p : C(Y, X)) (r : C(Q, P))
    (f : Family a p P) : Family a p Q :=
  ⟨f.val.comp ((ContinuousMap.id A).prodMap r), fun s ↦ f.property (s.1, r s.2)⟩

theorem natural_param [LocallyCompactSpace A] (a : C(A, X)) (p : C(Y, X))
    (r : C(Q, P)) (f : Family a p P) :
    relativeEquiv a p (paramPrecomp a p r f) = (relativeEquiv a p f).comp r := by
  ext _ _; rfl

@[expose] def domainPrecomp (a : C(A, X)) (p : C(Y, X)) (r : C(Q, A)) :
    C(OverMaps a p, OverMaps (a.comp r) p) :=
  ⟨fun f ↦ ⟨f.val.comp r, fun s ↦ f.property (r s)⟩,
    ((ContinuousMap.continuous_precomp r).comp continuous_subtype_val).subtype_mk _⟩

@[expose] def familyDomainPrecomp (a : C(A, X)) (p : C(Y, X)) (r : C(Q, A))
    (f : Family a p P) : Family (a.comp r) p P :=
  ⟨f.val.comp (r.prodMap (ContinuousMap.id P)), fun s ↦ f.property (r s.1, s.2)⟩

theorem natural_domain [LocallyCompactSpace A] [LocallyCompactSpace Q]
    (a : C(A, X)) (p : C(Y, X)) (r : C(Q, A)) (f : Family a p P) :
    relativeEquiv (a.comp r) p (familyDomainPrecomp a p r f) =
      (domainPrecomp a p r).comp (relativeEquiv a p f) := by
  ext _ _; rfl

variable {Z : Type*} [TopologicalSpace Z]

@[expose] def stagePostcomp (a : C(A, X)) (p : C(Y, X)) (q : C(Z, X)) (h : C(Y, Z))
    (hh : ∀ y, q (h y) = p y) : C(OverMaps a p, OverMaps a q) :=
  ⟨fun f ↦ ⟨h.comp f.val, fun x ↦ (hh (f.val x)).trans (f.property x)⟩,
    ((ContinuousMap.continuous_postcomp h).comp continuous_subtype_val).subtype_mk _⟩

@[expose] def familyStagePostcomp (a : C(A, X)) (p : C(Y, X)) (q : C(Z, X)) (h : C(Y, Z))
    (hh : ∀ y, q (h y) = p y) (f : Family a p P) : Family a q P :=
  ⟨h.comp f.val, fun z ↦ (hh (f.val z)).trans (f.property z)⟩

theorem natural_stage [LocallyCompactSpace A] (a : C(A, X)) (p : C(Y, X))
    (q : C(Z, X)) (h : C(Y, Z)) (hh : ∀ y, q (h y) = p y) (f : Family a p P) :
    relativeEquiv a q (familyStagePostcomp a p q h hh f) =
      (stagePostcomp a p q h hh).comp (relativeEquiv a p f) := by
  ext _ _; rfl

/-- Quotient prism descent: an over-`X` family on `Q × P` constant along a quotient
map `f : Q → A` descends to a continuous over-`X` family on `A × P` when `P` is
locally compact. Adapted from `@Yonoha`, `#4073#issuecomment-8030151611`. -/
@[expose] def descend [LocallyCompactSpace P] (a : C(A, X)) (p : C(Y, X))
    (f : C(Q, A)) (hf : IsQuotientMap f) (F : Family (a.comp f) p P)
    (H : A × P → Y) (hH : ∀ z : Q × P, H (f z.1, z.2) = F.val z) :
    Family a p P :=
  ⟨⟨H, hf.continuous_lift_prod_left (show Continuous (fun z : Q × P ↦ H (f z.1, z.2)) by
        convert F.val.continuous using 1
        funext z; exact hH z)⟩, fun z ↦ by
    obtain ⟨b, hb⟩ := hf.surjective z.1
    have h := hH (b, z.2)
    change H (f b, z.2) = F.val (b, z.2) at h
    rw [hb] at h
    change p (H (z.1, z.2)) = a z.1
    rw [h]
    exact (F.property (b, z.2)).trans (congrArg a hb)⟩

theorem descend_pullback [LocallyCompactSpace P]
    (a : C(A, X)) (p : C(Y, X)) (f : C(Q, A)) (hf : IsQuotientMap f)
    (F : Family (a.comp f) p P) (H : A × P → Y)
    (hH : ∀ z : Q × P, H (f z.1, z.2) = F.val z) :
    familyDomainPrecomp a p f (descend a p f hf F H hH) = F := by
  apply Subtype.ext
  ext z
  exact hH z

end Naturality

end RelativeExponential

section OverSectionsSingular

variable {X : TopCat.{u}}

/-- The compact-open space `M_X(p)` of global continuous sections of `p : Over X`. -/
abbrev OverSections (p : Over X) : Type u :=
  OverMaps (ContinuousMap.id X) p.hom.hom

/-- Postcomposition on global section spaces induced by a morphism `f : p ⟶ q` in `Over X`. -/
@[expose] def overSectionsMap {p q : Over X} (f : p ⟶ q) :
    C(OverSections p, OverSections q) :=
  stagePostcomp (ContinuousMap.id X) p.hom.hom q.hom.hom f.left.hom
    (fun y ↦ ConcreteCategory.congr_hom (Over.w f) y)

@[simp] theorem overSectionsMap_apply {p q : Over X} (f : p ⟶ q)
    (s : OverSections p) (x : X) :
    (overSectionsMap f s).val x = f.left (s.val x) := rfl

@[simp] theorem overSectionsMap_id (p : Over X) :
    overSectionsMap (𝟙 p) = ContinuousMap.id (OverSections p) := by
  ext s x; rfl

theorem overSectionsMap_comp {p q r : Over X} (f : p ⟶ q) (g : q ⟶ r) :
    overSectionsMap (f ≫ g) = (overSectionsMap g).comp (overSectionsMap f) := by
  ext s x; rfl

/-- Homeomorphism between the top open `(⊤ : Opens X)` and `X`. -/
private def topOpensHomeomorph (X : TopCat.{u}) : (⊤ : Opens X) ≃ₜ X where
  toFun := Subtype.val
  invFun x := ⟨x, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- For locally compact `X`, the relative singular simplicial set `relativeSingularSet p ⊤`
is canonically isomorphic to `TopCat.toSSet.obj (TopCat.of (OverSections p))`. -/
def relativeSingularSetIsoSingularOverSections [LocallyCompactSpace X] (p : Over X) :
    relativeSingularSet p ⊤ ≅ TopCat.toSSet.obj (TopCat.of (OverSections p)) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    { toFun := fun s ↦
        let F : Family (ContinuousMap.id X) p.hom.hom (StdSimplex ℝ (Fin (n.unop.len + 1))) :=
          ⟨s.val.comp ((⟨(topOpensHomeomorph X).symm, (topOpensHomeomorph X).symm.continuous⟩ :
            C(X, (⊤ : Opens X))).prodMap (ContinuousMap.id _)),
            fun z ↦ s.property (⟨z.1, trivial⟩, z.2)⟩
        (TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n).symm
          (relativeEquiv (ContinuousMap.id X) p.hom.hom F)
      invFun := fun t ↦
        let F := (relativeEquiv (ContinuousMap.id X) p.hom.hom).symm
          (TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n t)
        ⟨F.val.comp ((⟨topOpensHomeomorph X, (topOpensHomeomorph X).continuous⟩ :
            C((⊤ : Opens X), X)).prodMap (ContinuousMap.id _)),
          fun z ↦ F.property (z.1.val, z.2)⟩
      left_inv := fun s ↦ by
        apply Subtype.ext
        ext ⟨⟨x, hx⟩, w⟩
        dsimp only
        rw [Equiv.apply_symm_apply]
        rfl
      right_inv := fun t ↦ by
        apply (TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n).injective
        rw [Equiv.apply_symm_apply]
        ext w x
        rfl })
    (by
      rintro ⟨m⟩ ⟨n⟩ ⟨f⟩
      apply ConcreteCategory.hom_ext
      intro s
      apply (TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op n)).injective
      let F : Family (ContinuousMap.id X) p.hom.hom (StdSimplex ℝ (Fin (m.len + 1))) :=
        ⟨s.val.comp ((⟨(topOpensHomeomorph X).symm, (topOpensHomeomorph X).symm.continuous⟩ :
          C(X, (⊤ : Opens X))).prodMap (ContinuousMap.id _)),
          fun z ↦ s.property (⟨z.1, trivial⟩, z.2)⟩
      have hnat := TopCat.toSSetObjEquiv_naturality_apply
        (X := TopCat.of (OverSections p)) f
        ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op m)).symm
          (relativeEquiv (ContinuousMap.id X) p.hom.hom F))
      ext w x
      change ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op n)
          ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op n)).symm _)) w).val x =
        ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op n)
          ((TopCat.toSSet.obj (TopCat.of (OverSections p))).map f.op
            ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) (op m)).symm
              (relativeEquiv (ContinuousMap.id X) p.hom.hom F)))) w).val x
      rw [Equiv.apply_symm_apply, hnat w, Equiv.apply_symm_apply]
      rfl)

theorem relativeSingularSetIsoSingularOverSections_hom_apply [LocallyCompactSpace X]
    (p : Over X) (n : SimplexCategoryᵒᵖ) (s : RelativeSingularSimplex p ⊤ n.unop)
    (w : StdSimplex ℝ (Fin (n.unop.len + 1))) (x : X) :
    ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n
      ((relativeSingularSetIsoSingularOverSections p).hom.app n s)) w).val x =
      s.val (⟨x, trivial⟩, w) := by
  unfold relativeSingularSetIsoSingularOverSections
  change ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n
      ((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n).symm _)) w).val x = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem relativeSingularSetIsoSingularOverSections_naturality [LocallyCompactSpace X]
    {p q : Over X} (f : p ⟶ q) :
    relativeSingularPostcomp f ⊤ ≫ (relativeSingularSetIsoSingularOverSections q).hom =
      (relativeSingularSetIsoSingularOverSections p).hom ≫
        TopCat.toSSet.map (TopCat.ofHom (overSectionsMap f)) := by
  ext n s
  apply (TopCat.toSSetObjEquiv (TopCat.of (OverSections q)) n).injective
  ext w x
  change ((TopCat.toSSetObjEquiv (TopCat.of (OverSections q)) n
      ((relativeSingularSetIsoSingularOverSections q).hom.app n
        ((relativeSingularPostcomp f ⊤).app n s))) w).val x =
    ((TopCat.toSSetObjEquiv (TopCat.of (OverSections q)) n
      ((TopCat.toSSet.map (TopCat.ofHom (overSectionsMap f))).app n
        ((relativeSingularSetIsoSingularOverSections p).hom.app n s))) w).val x
  rw [relativeSingularSetIsoSingularOverSections_hom_apply]
  have hmap : ((TopCat.toSSetObjEquiv (TopCat.of (OverSections q)) n
      ((TopCat.toSSet.map (TopCat.ofHom (overSectionsMap f))).app n
        ((relativeSingularSetIsoSingularOverSections p).hom.app n s))) w).val x =
      f.left (((TopCat.toSSetObjEquiv (TopCat.of (OverSections p)) n
        ((relativeSingularSetIsoSingularOverSections p).hom.app n s)) w).val x) := rfl
  rw [hmap, relativeSingularSetIsoSingularOverSections_hom_apply]
  rfl

end OverSectionsSingular

/-! ### Section 4: Thin topological bar, diagonal simplicial bar, and filtered comparison -/

section FilteredBarComparison

variable {X : TopCat.{u}} {I : Type u} [SmallCategory I]

/-- The unique barycentric point of the 0-simplex `StdSimplex ℝ (Fin 1)`. -/
@[expose] def stdSimplexZero : StdSimplex ℝ (Fin 1) where
  weights := Finsupp.single 0 1
  nonneg j := by
    fin_cases j
    simp
  total := by simp

private theorem stdSimplexZero_unique (w : StdSimplex ℝ (Fin 1)) : w = stdSimplexZero := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  fin_cases j
  have ht := w.total
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_one] at ht
  simp [stdSimplexZero]

/-- The simplicial replacement space `[n] ↦ ⨿_{σ : (nerve I)_n} Y(σ(0))` of a strict
diagram `Y : I ⥤ Over X`. -/
@[expose] def simplicialReplacement (Y : I ⥤ Over X) : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (Σ σ : (nerve I).obj n, (Y.obj (σ.obj 0)).left)
  map {m n} f := TopCat.ofHom
    (X := TopCat.of (Σ σ : (nerve I).obj m, (Y.obj (σ.obj 0)).left))
    (Y := TopCat.of (Σ σ : (nerve I).obj n, (Y.obj (σ.obj 0)).left))
    ⟨fun p ↦ ⟨(nerve I).map f p.1,
        (Y.map (p.1.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).left p.2⟩,
      continuous_sigma fun σ ↦
        (continuous_sigmaMk (i := (nerve I).map f σ)).comp
          (Y.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).left.hom.continuous⟩
  map_id n := TopCat.Hom.ext (ContinuousMap.ext fun ⟨σ, y⟩ ↦ by
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · exact ConcreteCategory.congr_hom ((nerve I).map_id n) σ
    · change (Y.map (σ.map (𝟙 (0 : Fin (n.unop.len + 1))))).left y = y
      rw [σ.map_id, Y.map_id]
      rfl)
  map_comp {l m n} f g := TopCat.Hom.ext (ContinuousMap.ext fun ⟨σ, y⟩ ↦ by
    refine Sigma.ext ?_ ?_
    · exact ConcreteCategory.congr_hom ((nerve I).map_comp f g) σ
    · apply heq_of_eq
      change (Y.map (σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))))).left y =
        (Y.map (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))).left
          ((Y.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).left y)
      have harrow : σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))) =
          σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
          ((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))) := by
        change σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom (g.unop.toOrderHom 0)))) =
          σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
          σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0))))
        rw [← σ.map_comp]
        rfl
      rw [harrow]
      exact ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_comp _ _)) y)

/-- Label projection from `simplicialReplacement Y` to `nerve I` (discrete). -/
@[expose] def simplicialReplacementLabel (Y : I ⥤ Over X) :
    simplicialReplacement Y ⟶ nerve I ⋙ TopCat.discrete where
  app n := TopCat.ofHom
    (X := (simplicialReplacement Y).obj n) (Y := (nerve I ⋙ TopCat.discrete).obj n)
    ⟨Sigma.fst, continuous_sigma fun _ ↦ continuous_const⟩
  naturality _ _ _ := TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl)

/-- Morphism of simplicial replacements induced by a natural transformation `η : Y ⟶ Z`. -/
@[expose] def simplicialReplacementMap {Y Z : I ⥤ Over X} (η : Y ⟶ Z) :
    simplicialReplacement Y ⟶ simplicialReplacement Z where
  app n := TopCat.ofHom
    (X := (simplicialReplacement Y).obj n) (Y := (simplicialReplacement Z).obj n)
    ⟨fun p ↦ ⟨p.1, (η.app (p.1.obj 0)).left p.2⟩,
      continuous_sigma fun σ ↦ continuous_sigmaMk.comp (η.app (σ.obj 0)).left.hom.continuous⟩
  naturality _ _ f := TopCat.Hom.ext (ContinuousMap.ext fun ⟨σ, y⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hnat := η.naturality (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))
    exact ConcreteCategory.congr_hom (congrArg Over.Hom.left hnat) y)

/-- The thin topological bar `T_I(Y) : Over X` of a strict diagram `Y : I ⥤ Over X`. -/
@[expose] def thinBar (Y : I ⥤ Over X) : Over X :=
  Over.mk (TopCat.ofHom (X := TopCat.of (ThinRealization (simplicialReplacement Y))) (Y := X)
    (thinRealizationDesc
      (fun c ↦ (Y.obj (c.2.1.1.obj 0)).hom c.2.1.2)
      (continuous_sigma fun n ↦ by
        have hf : Continuous (fun p : (simplicialReplacement Y).obj (op n) ↦
            (Y.obj (p.1.obj 0)).hom p.2) :=
          continuous_sigma fun σ ↦ (Y.obj (σ.obj 0)).hom.hom.continuous
        exact hf.comp continuous_fst)
      (fun θ p w ↦ by
        change (Y.obj _).hom ((Y.map (p.1.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).left p.2) =
          (Y.obj (p.1.obj 0)).hom p.2
        exact ConcreteCategory.congr_hom (Over.w (Y.map _)) p.2)))

/-- Label map `T_I(Y) → |nerve I|` on the thin topological bar. -/
def thinBarLabel (Y : I ⥤ Over X) : C((thinBar Y).left, |nerve I|) :=
  thinRealizationLabel (simplicialReplacementLabel Y)

/-- Morphism of thin topological bars `T_I(Y) ⟶ T_I(Z)` over `X` induced by `η : Y ⟶ Z`. -/
@[expose] def thinBarMap {Y Z : I ⥤ Over X} (η : Y ⟶ Z) : thinBar Y ⟶ thinBar Z :=
  Over.homMk (TopCat.ofHom (X := (thinBar Y).left) (Y := (thinBar Z).left)
    (thinRealizationMap (simplicialReplacementMap η)))
    (TopCat.Hom.ext (ContinuousMap.ext fun z ↦ by
      induction z using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨n, ⟨σ, y⟩, w⟩
        change (Z.obj (σ.obj 0)).hom ((η.app (σ.obj 0)).left y) = (Y.obj (σ.obj 0)).hom y
        exact ConcreteCategory.congr_hom (Over.w (η.app (σ.obj 0))) y))

@[simp] theorem thinBarMap_id (Y : I ⥤ Over X) : thinBarMap (𝟙 Y) = 𝟙 (thinBar Y) := by
  apply Over.OverMorphism.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro z
  induction z using Quotient.inductionOn with
  | h c => rfl

theorem thinBarMap_comp {Y Z W : I ⥤ Over X} (η : Y ⟶ Z) (μ : Z ⟶ W) :
    thinBarMap (η ≫ μ) = thinBarMap η ≫ thinBarMap μ := by
  apply Over.OverMorphism.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro z
  induction z using Quotient.inductionOn with
  | h c => rfl

/-- Stage inclusion `Y(i) ⟶ T_I(Y)` over `X` for every `i : I`. -/
@[expose] def thinBarStageIncl (Y : I ⥤ Over X) (i : I) : Y.obj i ⟶ thinBar Y :=
  Over.homMk (TopCat.ofHom (X := (Y.obj i).left) (Y := (thinBar Y).left)
    ⟨fun y ↦ thinRealizationMk (simplicialReplacement Y)
        ⟨⦋0⦌, ⟨ComposableArrows.mk₀ i, y⟩, stdSimplexZero⟩,
      by
        have h1 : Continuous (fun y : (Y.obj i).left ↦
            (⟨ComposableArrows.mk₀ i, y⟩ : (simplicialReplacement Y).obj (op ⦋0⦌))) :=
          @continuous_sigmaMk ((nerve I).obj (op ⦋0⦌)) (fun σ ↦ (Y.obj (σ.obj 0)).left) _
            (ComposableArrows.mk₀ i)
        have h2 : Continuous (fun y : (Y.obj i).left ↦
            (⟨⦋0⦌, ⟨ComposableArrows.mk₀ i, y⟩, stdSimplexZero⟩ :
              ThinRealizationChart (simplicialReplacement Y))) :=
          (@continuous_sigmaMk SimplexCategory
            (fun m ↦ (simplicialReplacement Y).obj (op m) × StdSimplex ℝ (Fin (m.len + 1))) _
            ⦋0⦌).comp (h1.prodMk continuous_const)
        exact (continuous_thinRealizationMk _).comp h2⟩)
    (TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ rfl))

theorem thinBarStageIncl_naturality {Y Z : I ⥤ Over X} (η : Y ⟶ Z) (i : I) :
    η.app i ≫ thinBarStageIncl Z i = thinBarStageIncl Y i ≫ thinBarMap η := by
  apply Over.OverMorphism.ext
  apply TopCat.Hom.ext
  apply ContinuousMap.ext
  intro _
  rfl

/-- Applying the label map `thinBarLabel Y` to the stage inclusion `thinBarStageIncl Y i`
lands at the `0`-simplex `ComposableArrows.mk₀ i` in `|nerve I|`. -/
theorem thinBarLabel_thinBarStageIncl (Y : I ⥤ Over X) (i : I) (y : (Y.obj i).left) :
    thinBarLabel Y ((thinBarStageIncl Y i).left y) =
      realizationPoint (ComposableArrows.mk₀ i) stdSimplexZero := by
  change thinRealizationDiscreteHomeomorph (nerve I)
      (thinRealizationMk (nerve I ⋙ TopCat.discrete)
        ⟨⦋0⦌, ComposableArrows.mk₀ i, stdSimplexZero⟩) = _
  exact thinRealizationDiscreteHomeomorph_mk (nerve I) ⟨⦋0⦌, ComposableArrows.mk₀ i, stdSimplexZero⟩

/-- Diagonal simplicial bar `D_I(K)` of a diagram `K : I ⥤ SSet` with `n`-simplices
`(σ : (nerve I)_n, s : (K(σ(0)))_n)`. -/
@[expose] def diagBar (K : I ⥤ SSet.{u}) : SSet.{u} where
  obj n := Σ σ : (nerve I).obj n, (K.obj (σ.obj 0)).obj n
  map {m n} f := ↾fun p ↦ ⟨(nerve I).map f p.1,
    (K.map (p.1.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
      ((K.obj (p.1.obj 0)).map f p.2)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · exact ConcreteCategory.congr_hom ((nerve I).map_id n) σ
    · change (K.map (σ.map (𝟙 (0 : Fin (n.unop.len + 1))))).app n
        ((K.obj (σ.obj 0)).map (𝟙 n) s) = s
      rw [σ.map_id, K.map_id, (K.obj (σ.obj 0)).map_id]
      rfl
  map_comp {l m n} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · exact ConcreteCategory.congr_hom ((nerve I).map_comp f g) σ
    · change (K.map (σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))))).app n
          ((K.obj (σ.obj 0)).map (f ≫ g) s) =
        (K.map (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))).app n
          ((K.obj (((nerve I).map f σ).obj 0)).map g
            ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app m
              ((K.obj (σ.obj 0)).map f s)))
      have hnat := ConcreteCategory.congr_hom
        ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).naturality g)
        ((K.obj (σ.obj 0)).map f s)
      change (K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
          ((K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s)) =
        (K.obj (((nerve I).map f σ).obj 0)).map g
          ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app m
            ((K.obj (σ.obj 0)).map f s)) at hnat
      rw [← hnat]
      have harrow : σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))) =
          σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
          ((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))) := by
        change σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom (g.unop.toOrderHom 0)))) =
          σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
          σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0))))
        rw [← σ.map_comp]
        rfl
      rw [harrow]
      have hobj := ConcreteCategory.congr_hom ((K.obj (σ.obj 0)).map_comp f g) s
      change (K.obj (σ.obj 0)).map (f ≫ g) s =
        (K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s) at hobj
      rw [hobj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp
        (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))
        (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))) n)
        ((K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s))

/-- Label projection `D_I(K) ⟶ nerve I`. -/
@[expose] def diagBarLabel (K : I ⥤ SSet.{u}) : diagBar K ⟶ nerve I where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

/-- Morphism of diagonal simplicial bars induced by a natural transformation `α : K ⟶ L`. -/
@[expose] def diagBarMap {K L : I ⥤ SSet.{u}} (α : K ⟶ L) : diagBar K ⟶ diagBar L where
  app n := ↾fun p ↦ ⟨p.1, (α.app (p.1.obj 0)).app n p.2⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    have hnat1 := ConcreteCategory.congr_hom ((α.app (σ.obj 0)).naturality f) s
    change (α.app (σ.obj 0)).app n ((K.obj (σ.obj 0)).map f s) =
      (L.obj (σ.obj 0)).map f ((α.app (σ.obj 0)).app m s) at hnat1
    have hnat2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (α.naturality (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))) n)
      ((K.obj (σ.obj 0)).map f s)
    change (α.app (((nerve I).map f σ).obj 0)).app n
        ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
          ((K.obj (σ.obj 0)).map f s)) =
      (L.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
        ((L.obj (σ.obj 0)).map f ((α.app (σ.obj 0)).app m s))
    rw [← hnat1]
    exact hnat2

@[simp] theorem diagBarMap_id (K : I ⥤ SSet.{u}) : diagBarMap (𝟙 K) = 𝟙 (diagBar K) := by
  ext n ⟨σ, s⟩; rfl

theorem diagBarMap_comp {K L M : I ⥤ SSet.{u}} (α : K ⟶ L) (β : L ⟶ M) :
    diagBarMap (α ≫ β) = diagBarMap α ≫ diagBarMap β := by
  ext n ⟨σ, s⟩; rfl

/-- Stage inclusion `K(i) ⟶ D_I(K)` along the degenerate constant chain at `i : I`. -/
@[expose] def diagBarStageIncl (K : I ⥤ SSet.{u}) (i : I) : K.obj i ⟶ diagBar K where
  app n := ↾fun s ↦ ⟨(nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ i), s⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    intro s
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · have hcomp : (m.unop.const ⦋0⦌ 0).op ≫ f = (n.unop.const ⦋0⦌ 0).op := by
        apply Quiver.Hom.unop_inj
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext k
        exact Fin.eq_zero _
      change (nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ i) =
        (nerve I).map f ((nerve I).map (m.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ i))
      rw [← hcomp]
      exact ConcreteCategory.congr_hom ((nerve I).map_comp (m.unop.const ⦋0⦌ 0).op f)
        (ComposableArrows.mk₀ i)
    · change (K.obj i).map f s =
        (K.map ((ComposableArrows.mk₀ i).map (𝟙 (0 : Fin 1)))).app n ((K.obj i).map f s)
      rw [(ComposableArrows.mk₀ i).map_id, K.map_id]
      rfl

theorem diagBarStageIncl_naturality {K L : I ⥤ SSet.{u}} (α : K ⟶ L) (i : I) :
    α.app i ≫ diagBarStageIncl L i = diagBarStageIncl K i ≫ diagBarMap α := by
  ext n s; rfl

/-- The diagram `i ↦ relativeSingularSet (Y.obj i) ⊤` associated to `Y : I ⥤ Over X`. -/
@[expose] def relativeSectionDiagram (Y : I ⥤ Over X) : I ⥤ SSet.{u} where
  obj i := relativeSingularSet (Y.obj i) ⊤
  map f := relativeSingularPostcomp (Y.map f) ⊤
  map_id i := by
    ext n s
    apply Subtype.ext
    ext z
    change (Y.map (𝟙 i)).left (s.val z) = s.val z
    rw [Y.map_id]
    rfl
  map_comp f g := by
    ext n s
    apply Subtype.ext
    ext z
    change (Y.map (f ≫ g)).left (s.val z) = (Y.map g).left ((Y.map f).left (s.val z))
    rw [Y.map_comp]
    rfl

/-- Natural transformation `relativeSectionDiagram Y ⟶ relativeSectionDiagram Z` induced by `η`. -/
@[expose] def relativeSectionDiagramMap {Y Z : I ⥤ Over X} (η : Y ⟶ Z) :
    relativeSectionDiagram Y ⟶ relativeSectionDiagram Z where
  app i := relativeSingularPostcomp (η.app i) ⊤
  naturality i j f := by
    ext n s
    apply Subtype.ext
    ext z
    have hnat := η.naturality f
    exact ConcreteCategory.congr_hom (congrArg Over.Hom.left hnat) (s.val z)

/-- The explicit compact-source bar comparison morphism
`Φ : D_I(Sing_X(Y_-, X)) ⟶ Sing_X(T_I(Y), X)`, sending `(σ, s)` to
`(x, t) ↦ [n, ⟨σ, s(x, t)⟩, t]`. -/
@[expose] def barComparison (Y : I ⥤ Over X) :
    diagBar (relativeSectionDiagram Y) ⟶ relativeSingularSet (thinBar Y) ⊤ where
  app n := ↾fun p ↦
    ⟨⟨fun z ↦ thinRealizationMk (simplicialReplacement Y) ⟨n.unop, ⟨p.1, p.2.val z⟩, z.2⟩,
      by
        have h1 : Continuous (fun z : (⊤ : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (⟨p.1, p.2.val z⟩ : (simplicialReplacement Y).obj (op n.unop))) :=
          (continuous_sigmaMk (i := p.1)).comp p.2.val.continuous
        have h2 : Continuous (fun z : (⊤ : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (⟨n.unop, ⟨p.1, p.2.val z⟩, z.2⟩ :
              ThinRealizationChart (simplicialReplacement Y))) :=
          (continuous_sigmaMk (i := n.unop)).comp (h1.prodMk continuous_snd)
        exact (continuous_thinRealizationMk _).comp h2⟩,
     fun z ↦ p.2.property z⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    apply Subtype.ext
    ext ⟨x, w⟩
    change thinRealizationMk (simplicialReplacement Y)
        ⟨n.unop,
          ⟨(nerve I).map f σ,
            (Y.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).left
              (s.val (x, w.map f.unop.toOrderHom))⟩,
          w⟩ =
      thinRealizationMk (simplicialReplacement Y)
        ⟨m.unop, ⟨σ, s.val (x, w.map f.unop.toOrderHom)⟩, w.map f.unop.toOrderHom⟩
    exact thinRealizationMk_rel (simplicialReplacement Y) f.unop
      ⟨σ, s.val (x, w.map f.unop.toOrderHom)⟩ w

/-- `barComparison` is natural in strict diagram morphisms `η : Y ⟶ Z`. -/
theorem barComparison_naturality {Y Z : I ⥤ Over X} (η : Y ⟶ Z) :
    diagBarMap (relativeSectionDiagramMap η) ≫ barComparison Z =
      barComparison Y ≫ relativeSingularPostcomp (thinBarMap η) ⊤ := by
  ext n ⟨σ, s⟩
  apply Subtype.ext
  ext z
  rfl

/-- `barComparison` is compatible with every stage inclusion `i : I`. -/
theorem barComparison_stage (Y : I ⥤ Over X) (i : I) :
    diagBarStageIncl (relativeSectionDiagram Y) i ≫ barComparison Y =
      relativeSingularPostcomp (thinBarStageIncl Y i) ⊤ := by
  ext n s
  apply Subtype.ext
  ext ⟨x, w⟩
  change thinRealizationMk (simplicialReplacement Y)
      ⟨n.unop, ⟨(nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ i), s.val (x, w)⟩, w⟩ =
    thinRealizationMk (simplicialReplacement Y)
      ⟨⦋0⦌, ⟨ComposableArrows.mk₀ i, s.val (x, w)⟩, stdSimplexZero⟩
  have hrel := thinRealizationMk_rel (simplicialReplacement Y) (n.unop.const ⦋0⦌ 0)
    ⟨ComposableArrows.mk₀ i, s.val (x, w)⟩ w
  rw [stdSimplexZero_unique (w.map (n.unop.const ⦋0⦌ 0).toOrderHom)] at hrel
  have hmap : (simplicialReplacement Y).map (n.unop.const ⦋0⦌ 0).op
      ⟨ComposableArrows.mk₀ i, s.val (x, w)⟩ =
      ⟨(nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ i), s.val (x, w)⟩ := by
    refine Sigma.ext rfl (heq_of_eq ?_)
    change (Y.map ((ComposableArrows.mk₀ i).map (𝟙 (0 : Fin 1)))).left (s.val (x, w)) = s.val (x, w)
    rw [(ComposableArrows.mk₀ i).map_id, Y.map_id]
    rfl
  rw [hmap] at hrel
  exact hrel

/-- The canonical evaluation map `|relativeSingularSet p ⊤| → OverSections p` for
locally compact `X`. -/
def stageAdjoint [LocallyCompactSpace X] (p : Over X) :
    C(|relativeSingularSet p ⊤|, OverSections p) :=
  (sSetTopAdj.counit.app (TopCat.of (OverSections p))).hom.comp
    (toTop.map (relativeSingularSetIsoSingularOverSections p).hom).hom

/-- At every stage `p : Over X`, `stageAdjoint p` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_stageAdjoint [LocallyCompactSpace X] (p : Over X) :
    IsWeakHomotopyEquivalence (stageAdjoint p) :=
  (singularEvaluationCounit_isWeakHomotopyEquivalence (TopCat.of (OverSections p))).comp
    (isWeakHomotopyEquivalence_of_isIso
      (toTop.map (relativeSingularSetIsoSingularOverSections p).hom))

theorem stageAdjoint_naturality [LocallyCompactSpace X] {p q : Over X} (f : p ⟶ q) :
    (overSectionsMap f).comp (stageAdjoint p) =
      (stageAdjoint q).comp (toTop.map (relativeSingularPostcomp f ⊤)).hom := by
  have hnat1 : toTop.map (relativeSingularPostcomp f ⊤) ≫
      toTop.map (relativeSingularSetIsoSingularOverSections q).hom =
      toTop.map (relativeSingularSetIsoSingularOverSections p).hom ≫
        toTop.map (TopCat.toSSet.map (TopCat.ofHom (overSectionsMap f))) := by
    rw [← toTop.map_comp, ← toTop.map_comp, relativeSingularSetIsoSingularOverSections_naturality]
  have hnat2 := sSetTopAdj.counit.naturality (TopCat.ofHom (overSectionsMap f))
  dsimp only [Functor.comp_map, Functor.id_map] at hnat2
  have hcomp : toTop.map (relativeSingularSetIsoSingularOverSections p).hom ≫
      sSetTopAdj.counit.app (TopCat.of (OverSections p)) ≫ TopCat.ofHom (overSectionsMap f) =
      toTop.map (relativeSingularPostcomp f ⊤) ≫
        toTop.map (relativeSingularSetIsoSingularOverSections q).hom ≫
        sSetTopAdj.counit.app (TopCat.of (OverSections q)) := by
    rw [← hnat2, ← Category.assoc, ← hnat1, Category.assoc]
  exact congrArg TopCat.Hom.hom hcomp

theorem stageAdjoint_realizationPoint [LocallyCompactSpace X] (p : Over X)
    {d : ℕ} (s : RelativeSingularSimplex p ⊤ ⦋d⦌) (w : StdSimplex ℝ (Fin (d + 1))) (x : X) :
    (stageAdjoint p (realizationPoint s w)).val x = s.val (⟨x, trivial⟩, w) := by
  change ((sSetTopAdj.counit.app (TopCat.of (OverSections p)))
      (toTop.map (relativeSingularSetIsoSingularOverSections p).hom (realizationPoint s w))).val x = _
  rw [realizationPoint_naturality, realizationPoint_homEquiv_apply]
  dsimp only [Functor.id_obj]
  have htri : sSetTopAdj.homEquiv (TopCat.toSSet.obj (TopCat.of (OverSections p)))
      (TopCat.of (OverSections p)) (sSetTopAdj.counit.app (TopCat.of (OverSections p))) = 𝟙 _ := by
    rw [Adjunction.homEquiv_unit]
    exact sSetTopAdj.right_triangle_components (TopCat.of (OverSections p))
  rw [htri]
  exact relativeSingularSetIsoSingularOverSections_hom_apply p (op ⦋d⦌) s w x

/-- Continuous section-space adjoint `|D_I(K)| → M_X(T_I(Y))` of `barComparison Y`. -/
def barComparisonAdjoint [LocallyCompactSpace X] (Y : I ⥤ Over X) :
    C(|diagBar (relativeSectionDiagram Y)|, OverSections (thinBar Y)) :=
  (stageAdjoint (thinBar Y)).comp (toTop.map (barComparison Y)).hom

theorem barComparisonAdjoint_realizationPoint [LocallyCompactSpace X] (Y : I ⥤ Over X)
    {d : ℕ} (p : (diagBar (relativeSectionDiagram Y)) _⦋d⦌)
    (w : StdSimplex ℝ (Fin (d + 1))) (x : X) :
    (barComparisonAdjoint Y (realizationPoint p w)).val x =
      thinRealizationMk (simplicialReplacement Y) ⟨⦋d⦌, ⟨p.1, p.2.val (⟨x, trivial⟩, w)⟩, w⟩ := by
  change (stageAdjoint (thinBar Y) (toTop.map (barComparison Y) (realizationPoint p w))).val x = _
  rw [realizationPoint_naturality, stageAdjoint_realizationPoint]
  rfl

theorem barComparisonAdjoint_naturality [LocallyCompactSpace X] {Y Z : I ⥤ Over X} (η : Y ⟶ Z) :
    (overSectionsMap (thinBarMap η)).comp (barComparisonAdjoint Y) =
      (barComparisonAdjoint Z).comp (toTop.map (diagBarMap (relativeSectionDiagramMap η))).hom := by
  unfold barComparisonAdjoint
  rw [← ContinuousMap.comp_assoc, stageAdjoint_naturality, ContinuousMap.comp_assoc]
  have h : (toTop.map (relativeSingularPostcomp (thinBarMap η) ⊤)).hom.comp
      (toTop.map (barComparison Y)).hom =
      (toTop.map (barComparison Z)).hom.comp
        (toTop.map (diagBarMap (relativeSectionDiagramMap η))).hom := by
    have h' : toTop.map (barComparison Y) ≫ toTop.map (relativeSingularPostcomp (thinBarMap η) ⊤) =
        toTop.map (diagBarMap (relativeSectionDiagramMap η)) ≫ toTop.map (barComparison Z) := by
      rw [← toTop.map_comp, ← toTop.map_comp, barComparison_naturality]
    exact congrArg TopCat.Hom.hom h'
  rw [h, ← ContinuousMap.comp_assoc]

theorem barComparisonAdjoint_stage [LocallyCompactSpace X] (Y : I ⥤ Over X) (i : I) :
    (barComparisonAdjoint Y).comp
        (toTop.map (diagBarStageIncl (relativeSectionDiagram Y) i)).hom =
      (overSectionsMap (thinBarStageIncl Y i)).comp (stageAdjoint (Y.obj i)) := by
  unfold barComparisonAdjoint
  rw [stageAdjoint_naturality, ContinuousMap.comp_assoc]
  have h : (toTop.map (barComparison Y)).hom.comp
      (toTop.map (diagBarStageIncl (relativeSectionDiagram Y) i)).hom =
      (toTop.map (relativeSingularPostcomp (thinBarStageIncl Y i) ⊤)).hom := by
    have h' : toTop.map (diagBarStageIncl (relativeSectionDiagram Y) i) ≫
        toTop.map (barComparison Y) =
        toTop.map (relativeSingularPostcomp (thinBarStageIncl Y i) ⊤) := by
      rw [← toTop.map_comp, barComparison_stage]
      rfl
    exact congrArg TopCat.Hom.hom h'
  rw [h]
  rfl

/-- `barComparison Y` is a geometric (Kan–Quillen) weak equivalence if and only if its
continuous section-space adjoint `barComparisonAdjoint Y` is a weak homotopy equivalence. -/
theorem simplicialGeometricWeakEquivalences_barComparison_iff [LocallyCompactSpace X]
    (Y : I ⥤ Over X) :
    simplicialGeometricWeakEquivalences (barComparison Y) ↔
      IsWeakHomotopyEquivalence (barComparisonAdjoint Y) :=
  ((isWeakHomotopyEquivalence_stageAdjoint (thinBar Y)).comp_left_iff
    (toTop.map (barComparison Y)).hom).symm

/-! #### Subbars over a simplicial subcomplex `A : (nerve I).Subcomplex` -/

/-- The thin topological subbar `T_A(Y) : Over X` over a subcomplex `A : (nerve I).Subcomplex`. -/
@[expose] def thinBarSub (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) : Over X :=
  Over.mk (TopCat.ofHom
    (X := TopCat.of (ThinRealization
      (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A)))
    (Y := X)
    ((thinBar Y).hom.hom.comp
      (thinRealizationMap
        (labeledSubspaceIncl (simplicialReplacement Y) (simplicialReplacementLabel Y) A))))

/-- Inclusion `T_A(Y) ⟶ T_I(Y)` over `X`. -/
@[expose] def thinBarSubIncl (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    thinBarSub Y A ⟶ thinBar Y :=
  Over.homMk (TopCat.ofHom
    (X := (thinBarSub Y A).left) (Y := (thinBar Y).left)
    (thinRealizationMap
      (labeledSubspaceIncl (simplicialReplacement Y) (simplicialReplacementLabel Y) A))) rfl

/-- Closed label-preimage homeomorphism `T_A(Y) ≃ₜ thinBarLabel Y ⁻¹' |A|`. -/
def thinBarSubHomeomorph (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    (thinBarSub Y A).left ≃ₜ
      ((thinBarLabel Y) ⁻¹' Set.range (toTop.map A.ι) : Set (thinBar Y).left) :=
  thinRealizationSubcomplexHomeomorph (simplicialReplacement Y) (simplicialReplacementLabel Y) A

theorem thinBarSubHomeomorph_apply (Y : I ⥤ Over X) (A : (nerve I).Subcomplex)
    (z : (thinBarSub Y A).left) :
    (thinBarSubHomeomorph Y A z).val = (thinBarSubIncl Y A).left z :=
  thinRealizationSubcomplexHomeomorph_apply
    (simplicialReplacement Y) (simplicialReplacementLabel Y) A z

/-- `thinBarSubIncl Y A` is a closed embedding on underlying spaces. -/
theorem isClosedEmbedding_thinBarSubIncl (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    IsClosedEmbedding (thinBarSubIncl Y A).left :=
  isClosedEmbedding_thinRealizationSubcomplex
    (simplicialReplacement Y) (simplicialReplacementLabel Y) A

/-- Diagonal simplicial subbar `D_A(K)` over a subcomplex `A : (nerve I).Subcomplex`. -/
@[expose] def diagBarSub (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex) : SSet.{u} where
  obj n := Σ σ : A.toSSet.obj n, (K.obj (σ.val.obj 0)).obj n
  map {m n} f := ↾fun p ↦ ⟨A.toSSet.map f p.1,
    (K.map (p.1.val.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
      ((K.obj (p.1.val.obj 0)).map f p.2)⟩
  map_id n := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨σ, hσ⟩, s⟩
    refine Sigma.ext (ConcreteCategory.congr_hom (A.toSSet.map_id n) ⟨σ, hσ⟩) (heq_of_eq ?_)
    change (K.map (σ.map (𝟙 (0 : Fin (n.unop.len + 1))))).app n
      ((K.obj (σ.obj 0)).map (𝟙 n) s) = s
    rw [σ.map_id, K.map_id, (K.obj (σ.obj 0)).map_id]
    rfl
  map_comp {l m n} f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨σ, hσ⟩, s⟩
    refine Sigma.ext (ConcreteCategory.congr_hom (A.toSSet.map_comp f g) ⟨σ, hσ⟩)
      (heq_of_eq ?_)
    change (K.map (σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))))).app n
        ((K.obj (σ.obj 0)).map (f ≫ g) s) =
      (K.map (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))).app n
        ((K.obj (((nerve I).map f σ).obj 0)).map g
          ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app m
            ((K.obj (σ.obj 0)).map f s)))
    have hnat := ConcreteCategory.congr_hom
      ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).naturality g)
      ((K.obj (σ.obj 0)).map f s)
    change (K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
        ((K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s)) =
      (K.obj (((nerve I).map f σ).obj 0)).map g
        ((K.map (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app m
          ((K.obj (σ.obj 0)).map f s)) at hnat
    rw [← hnat]
    have harrow : σ.map (homOfLE (Fin.zero_le ((g.unop ≫ f.unop).toOrderHom 0))) =
        σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
        ((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))) := by
      change σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom (g.unop.toOrderHom 0)))) =
        σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))) ≫
        σ.map (homOfLE (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0))))
      rw [← σ.map_comp]
      rfl
    rw [harrow]
    have hobj := ConcreteCategory.congr_hom ((K.obj (σ.obj 0)).map_comp f g) s
    change (K.obj (σ.obj 0)).map (f ≫ g) s =
      (K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s) at hobj
    rw [hobj]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp
      (σ.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))
      (((nerve I).map f σ).map (homOfLE (Fin.zero_le (g.unop.toOrderHom 0))))) n)
      ((K.obj (σ.obj 0)).map g ((K.obj (σ.obj 0)).map f s))

/-- Inclusion `D_A(K) ⟶ D_I(K)` of the diagonal simplicial subbar. -/
@[expose] def diagBarSubIncl (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex) :
    diagBarSub K A ⟶ diagBar K where
  app _ := ↾fun p ↦ ⟨p.1.val, p.2⟩
  naturality _ _ _ := rfl

/-- Closed label-preimage homeomorphism `|D_A(K)| ≃ₜ |diagBarLabel K|⁻¹(|A|)`. -/
def diagBarSubHomeomorph (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex) :
    |diagBarSub K A| ≃ₜ
      ((toTop.map (diagBarLabel K)) ⁻¹' Set.range (toTop.map A.ι) : Set |diagBar K|) := by
  let E := diagBar K ⋙ TopCat.discrete
  let π : E ⟶ nerve I ⋙ TopCat.discrete := Functor.whiskerRight (diagBarLabel K) TopCat.discrete
  let eIso : (diagBarSub K A ⋙ TopCat.discrete) ≅ labeledSubspace E π A :=
    NatIso.ofComponents (fun n ↦ TopCat.isoOfHomeo
      { toFun := fun p ↦ ⟨⟨p.1.val, p.2⟩, p.1.property⟩
        invFun := fun p ↦ ⟨⟨p.val.1, p.property⟩, p.val.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          have : DiscreteTopology ((diagBarSub K A ⋙ TopCat.discrete).obj n) := ⟨rfl⟩
          exact continuous_of_discreteTopology
        continuous_invFun := by
          have : DiscreteTopology (E.obj n) := ⟨rfl⟩
          have : DiscreteTopology ((labeledSubspace E π A).obj n) :=
            inferInstanceAs (DiscreteTopology {e : E.obj n // π.app n e ∈ A.obj n})
          exact continuous_of_discreteTopology })
      (fun _ ↦ TopCat.Hom.ext (ContinuousMap.ext fun _ ↦ Subtype.ext rfl))
  let hMapIso : ThinRealization (diagBarSub K A ⋙ TopCat.discrete) ≃ₜ
      ThinRealization (labeledSubspace E π A) :=
    { toFun := thinRealizationMap eIso.hom
      invFun := thinRealizationMap eIso.inv
      left_inv := fun z ↦ by
        change ((thinRealizationMap eIso.inv).comp (thinRealizationMap eIso.hom)) z = z
        rw [← thinRealizationMap_comp, Iso.hom_inv_id, thinRealizationMap_id]; rfl
      right_inv := fun z ↦ by
        change ((thinRealizationMap eIso.hom).comp (thinRealizationMap eIso.inv)) z = z
        rw [← thinRealizationMap_comp, Iso.inv_hom_id, thinRealizationMap_id]; rfl
      continuous_toFun := (thinRealizationMap eIso.hom).continuous
      continuous_invFun := (thinRealizationMap eIso.inv).continuous }
  have hLabelEq : ∀ z : ThinRealization E,
      toTop.map (diagBarLabel K) (thinRealizationDiscreteHomeomorph (diagBar K) z) =
        thinRealizationLabel π z :=
    fun z ↦ thinRealizationDiscreteHomeomorph_naturality (diagBarLabel K) z
  let hPre : ((thinRealizationLabel π) ⁻¹' Set.range (toTop.map A.ι) : Set (ThinRealization E)) ≃ₜ
      ((toTop.map (diagBarLabel K)) ⁻¹' Set.range (toTop.map A.ι) : Set |diagBar K|) :=
    { toFun := fun z ↦ ⟨thinRealizationDiscreteHomeomorph (diagBar K) z.val, by
        change toTop.map (diagBarLabel K) (thinRealizationDiscreteHomeomorph (diagBar K) z.val) ∈
          Set.range (toTop.map A.ι)
        rw [hLabelEq]
        exact z.property⟩
      invFun := fun z ↦ ⟨(thinRealizationDiscreteHomeomorph (diagBar K)).symm z.val, by
        change thinRealizationLabel π ((thinRealizationDiscreteHomeomorph (diagBar K)).symm z.val) ∈
          Set.range (toTop.map A.ι)
        rw [← hLabelEq, Homeomorph.apply_symm_apply]
        exact z.property⟩
      left_inv := fun z ↦ Subtype.ext ((thinRealizationDiscreteHomeomorph (diagBar K)).symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext ((thinRealizationDiscreteHomeomorph (diagBar K)).apply_symm_apply z.val)
      continuous_toFun :=
        ((thinRealizationDiscreteHomeomorph (diagBar K)).continuous.comp continuous_subtype_val).subtype_mk
          (fun z ↦ by
            change toTop.map (diagBarLabel K) (thinRealizationDiscreteHomeomorph (diagBar K) z.val) ∈
              Set.range (toTop.map A.ι)
            rw [hLabelEq]
            exact z.property)
      continuous_invFun :=
        ((thinRealizationDiscreteHomeomorph (diagBar K)).symm.continuous.comp continuous_subtype_val).subtype_mk
          (fun z ↦ by
            change thinRealizationLabel π ((thinRealizationDiscreteHomeomorph (diagBar K)).symm z.val) ∈
              Set.range (toTop.map A.ι)
            rw [← hLabelEq, Homeomorph.apply_symm_apply]
            exact z.property) }
  exact ((thinRealizationDiscreteHomeomorph (diagBarSub K A)).symm.trans
    (hMapIso.trans (thinRealizationSubcomplexHomeomorph E π A))).trans hPre

theorem diagBarSubHomeomorph_apply (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex)
    (z : |diagBarSub K A|) :
    (diagBarSubHomeomorph K A z).val = toTop.map (diagBarSubIncl K A) z := by
  obtain ⟨d, p, w, rfl⟩ := exists_realizationPoint z
  unfold diagBarSubHomeomorph
  have h1 : (thinRealizationDiscreteHomeomorph (diagBarSub K A)).symm (realizationPoint p w) =
      thinRealizationMk (diagBarSub K A ⋙ TopCat.discrete) ⟨⦋d⦌, p, w⟩ :=
    (thinRealizationDiscreteHomeomorph (diagBarSub K A)).symm_apply_eq.mpr rfl
  change thinRealizationDiscreteHomeomorph (diagBar K)
      (thinRealizationSubcomplexHomeomorph _ _ A
        (thinRealizationMap _ ((thinRealizationDiscreteHomeomorph (diagBarSub K A)).symm
          (realizationPoint p w)))).val = _
  rw [h1, thinRealizationSubcomplexHomeomorph_apply, thinRealizationMap_mk, thinRealizationMap_mk,
    thinRealizationDiscreteHomeomorph_mk]
  exact (realizationPoint_naturality (diagBarSubIncl K A) p w).symm

/-- Restricted bar comparison `D_A(K) ⟶ Sing_X(T_A(Y), X)` over `A : (nerve I).Subcomplex`. -/
@[expose] def barComparisonSub (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    diagBarSub (relativeSectionDiagram Y) A ⟶ relativeSingularSet (thinBarSub Y A) ⊤ where
  app n := ↾fun p ↦
    ⟨⟨fun z ↦ thinRealizationMk
        (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A)
        ⟨n.unop, ⟨⟨p.1.val, p.2.val z⟩, p.1.property⟩, z.2⟩,
      by
        have h1 : Continuous (fun z : (⊤ : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (⟨p.1.val, p.2.val z⟩ : (simplicialReplacement Y).obj (op n.unop))) :=
          (continuous_sigmaMk (i := p.1.val)).comp p.2.val.continuous
        have h2 : Continuous (fun z : (⊤ : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (⟨⟨p.1.val, p.2.val z⟩, p.1.property⟩ :
              (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A).obj
                (op n.unop))) :=
          h1.subtype_mk (fun _ ↦ p.1.property)
        have h3 : Continuous (fun z : (⊤ : Set X) × StdSimplex ℝ (Fin (n.unop.len + 1)) ↦
            (⟨n.unop, ⟨⟨p.1.val, p.2.val z⟩, p.1.property⟩, z.2⟩ :
              ThinRealizationChart
                (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A))) :=
          (continuous_sigmaMk (i := n.unop)).comp (h2.prodMk continuous_snd)
        exact (continuous_thinRealizationMk _).comp h3⟩,
     fun z ↦ p.2.property z⟩
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨σ, hσ⟩, s⟩
    apply Subtype.ext
    ext ⟨x, w⟩
    exact thinRealizationMk_rel
      (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A) f.unop
      ⟨⟨σ, s.val (x, w.map f.unop.toOrderHom)⟩, hσ⟩ w

theorem barComparisonSub_incl (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    barComparisonSub Y A ≫ relativeSingularPostcomp (thinBarSubIncl Y A) ⊤ =
      diagBarSubIncl (relativeSectionDiagram Y) A ≫ barComparison Y := by
  ext n ⟨⟨σ, hσ⟩, s⟩
  apply Subtype.ext
  ext z
  rfl

def barComparisonSubAdjoint [LocallyCompactSpace X] (Y : I ⥤ Over X) (A : (nerve I).Subcomplex) :
    C(|diagBarSub (relativeSectionDiagram Y) A|, OverSections (thinBarSub Y A)) :=
  (stageAdjoint (thinBarSub Y A)).comp (toTop.map (barComparisonSub Y A)).hom

theorem barComparisonSubAdjoint_incl [LocallyCompactSpace X] (Y : I ⥤ Over X)
    (A : (nerve I).Subcomplex) :
    (overSectionsMap (thinBarSubIncl Y A)).comp (barComparisonSubAdjoint Y A) =
      (barComparisonAdjoint Y).comp
        (toTop.map (diagBarSubIncl (relativeSectionDiagram Y) A)).hom := by
  unfold barComparisonSubAdjoint barComparisonAdjoint
  rw [← ContinuousMap.comp_assoc, stageAdjoint_naturality, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc]
  have h : (toTop.map (relativeSingularPostcomp (thinBarSubIncl Y A) ⊤)).hom.comp
      (toTop.map (barComparisonSub Y A)).hom =
      (toTop.map (barComparison Y)).hom.comp
        (toTop.map (diagBarSubIncl (relativeSectionDiagram Y) A)).hom := by
    have h' : toTop.map (barComparisonSub Y A) ≫
        toTop.map (relativeSingularPostcomp (thinBarSubIncl Y A) ⊤) =
        toTop.map (diagBarSubIncl (relativeSectionDiagram Y) A) ≫
        toTop.map (barComparison Y) := by
      rw [← toTop.map_comp, ← toTop.map_comp, barComparisonSub_incl]
    exact congrArg TopCat.Hom.hom h'
  rw [h]

/-! #### Right-cone collapse maps and prisms for finite subcomplexes `A ⊆ nerve I` -/

private theorem finset_sum_finsupp_apply {α β : Type*} (s : Finset α) (g : α → β →₀ ℝ) (j : β) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem mapDomain_apply_fintype {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (x : α →₀ ℝ) (j : β) :
    Finsupp.mapDomain f x j = ∑ i : α, if f i = j then x i else 0 := by
  unfold Finsupp.mapDomain
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ Finsupp.single_zero _), finset_sum_finsupp_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finsupp.single_apply]

/-- Appending weight `r ∈ [0, 1]` at the final vertex of `StdSimplex ℝ (Fin (d + 2))`. -/
private def appendWeight {d : ℕ} (w : StdSimplex ℝ (Fin (d + 1))) (r : unitInterval) :
    StdSimplex ℝ (Fin (d + 2)) where
  weights := Finsupp.onFinset Finset.univ
    (Fin.lastCases (motive := fun _ ↦ ℝ) (r : ℝ) (fun k ↦ (1 - (r : ℝ)) * w.weights k))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg j := by
    change 0 ≤ Fin.lastCases (motive := fun _ ↦ ℝ) (r : ℝ) (fun k ↦ (1 - (r : ℝ)) * w.weights k) j
    refine Fin.lastCases ?_ ?_ j
    · simp [r.property.1]
    · intro k
      simp only [Fin.lastCases_castSucc]
      exact mul_nonneg (sub_nonneg.mpr r.property.2) (w.nonneg k)
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    simp only [Finsupp.onFinset_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, ← Finset.mul_sum]
    have hsum : ∑ k : Fin (d + 1), w.weights k = 1 := by
      have ht := w.total
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at ht
      exact ht
    rw [hsum, mul_one, sub_add_cancel]

private theorem continuous_appendWeight (d : ℕ) :
    Continuous (fun p : StdSimplex ℝ (Fin (d + 1)) × unitInterval ↦ appendWeight p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d + 2))).continuous_iff]
  refine continuous_pi fun j ↦ ?_
  change Continuous (fun p : StdSimplex ℝ (Fin (d + 1)) × unitInterval ↦
    Fin.lastCases (motive := fun _ ↦ ℝ) (p.2 : ℝ) (fun k ↦ (1 - (p.2 : ℝ)) * p.1.weights k) j)
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.lastCases_last]
    exact continuous_subtype_val.comp continuous_snd
  · intro k
    simp only [Fin.lastCases_castSucc]
    exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      ((StdSimplex.continuous_weights_apply ℝ k).comp continuous_fst)

private theorem appendWeight_zero {d : ℕ} (w : StdSimplex ℝ (Fin (d + 1))) :
    appendWeight w 0 = w.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌).toOrderHom := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map]
  change Fin.lastCases (motive := fun _ ↦ ℝ) (0 : ℝ) (fun k ↦ (1 - (0 : ℝ)) * w.weights k) j = _
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.lastCases_last]
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨k, hk⟩
    exact Fin.castSucc_ne_last k hk
  · intro k
    simp only [Fin.lastCases_castSucc, sub_zero, one_mul]
    have hinj : Function.Injective (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌).toOrderHom :=
      fun a b h ↦ Fin.castSucc_injective (d + 1) h
    exact (Finsupp.mapDomain_apply_of_injective hinj w.weights k).symm

private theorem appendWeight_one {d : ℕ} (w : StdSimplex ℝ (Fin (d + 1))) :
    appendWeight w 1 = stdSimplexZero.map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌).toOrderHom := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map]
  change Fin.lastCases (motive := fun _ ↦ ℝ) (1 : ℝ) (fun k ↦ (1 - (1 : ℝ)) * w.weights k) j = _
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.lastCases_last]
    have hinj : Function.Injective (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌).toOrderHom :=
      fun a b _ ↦ (Fin.eq_zero a).trans (Fin.eq_zero b).symm
    have h0 : (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌).toOrderHom 0 = Fin.last (d + 1) := rfl
    rw [← h0, Finsupp.mapDomain_apply_of_injective hinj stdSimplexZero.weights 0]
    simp [stdSimplexZero]
  · intro k
    simp only [Fin.lastCases_castSucc, sub_self, zero_mul]
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨a, ha⟩
    have ha0 : a = 0 := Fin.eq_zero a
    subst ha0
    exact Fin.castSucc_ne_last k ha.symm

private theorem appendWeight_map {r d : ℕ} (θ : ⦋r⦌ ⟶ ⦋d⦌)
    (w : StdSimplex ℝ (Fin (r + 1))) (t : unitInterval) :
    appendWeight (w.map θ.toOrderHom) t =
      (appendWeight w t).map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom := by
  apply StdSimplex.ext
  ext j
  rw [StdSimplex.weights_map, mapDomain_apply_fintype, Fin.sum_univ_castSucc]
  simp only [joinPointMap_castSucc, joinPointMap_last]
  change Fin.lastCases (motive := fun _ ↦ ℝ) (t : ℝ)
      (fun k ↦ (1 - (t : ℝ)) * (w.map θ.toOrderHom).weights k) j = _
  refine Fin.lastCases ?_ ?_ j
  · simp only [Fin.lastCases_last, Fin.castSucc_ne_last, ↓reduceIte, Finset.sum_const_zero,
      zero_add]
    simp [appendWeight]
  · intro k
    simp only [Fin.lastCases_castSucc, (Fin.castSucc_ne_last k).symm, ↓reduceIte, add_zero,
      Fin.castSucc_inj]
    rw [StdSimplex.weights_map, mapDomain_apply_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp [appendWeight]

/-- Homeomorphism identifying degree `n` of the labeled simplicial replacement with the
explicit disjoint union over simplices in `A`. -/
private def labeledSimplicialReplacementHomeomorph (Y : I ⥤ Over X) (A : (nerve I).Subcomplex)
    (n : SimplexCategoryᵒᵖ) :
    ((labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A).obj n) ≃ₜ
      (Σ σ : A.toSSet.obj n, (Y.obj (σ.val.obj 0)).left) where
  toFun e := ⟨⟨e.val.1, e.property⟩, e.val.2⟩
  invFun p := ⟨⟨p.1.val, p.2⟩, p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine continuous_def.mpr fun U hU ↦ ?_
    rw [isOpen_sigma_iff] at hU
    let V : Set (Σ σ : (nerve I).obj n, (Y.obj (σ.obj 0)).left) :=
      Set.ofPred fun p : Σ σ : (nerve I).obj n, (Y.obj (σ.obj 0)).left ↦
        ∃ h : p.1 ∈ A.obj n, p.2 ∈ Sigma.mk (⟨p.1, h⟩ : A.toSSet.obj n) ⁻¹' U
    have hV : IsOpen V := by
      rw [isOpen_sigma_iff]
      intro σ
      by_cases hσ : σ ∈ A.obj n
      · have heq : Sigma.mk σ ⁻¹' V = Sigma.mk (⟨σ, hσ⟩ : A.toSSet.obj n) ⁻¹' U := by
          ext y
          simp only [Set.mem_preimage, V]
          exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨hσ, hy⟩⟩
        rw [heq]
        exact hU ⟨σ, hσ⟩
      · have heq : Sigma.mk σ ⁻¹' V = ∅ := by
          ext y
          simp only [Set.mem_preimage, V, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h, _⟩
          exact hσ h
        rw [heq]
        exact isOpen_empty
    have hpre : (fun e : (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A).obj n ↦
        (⟨⟨e.val.1, e.property⟩, e.val.2⟩ : Σ σ : A.toSSet.obj n, (Y.obj (σ.val.obj 0)).left)) ⁻¹' U =
        Subtype.val ⁻¹' V := by
      ext e
      simp only [Set.mem_preimage, V]
      exact ⟨fun h ↦ ⟨e.property, h⟩, fun ⟨_, h⟩ ↦ h⟩
    rw [hpre]
    exact hV.preimage continuous_subtype_val
  continuous_invFun := continuous_sigma fun σ ↦ by
    have hf : Continuous (fun y : (Y.obj (σ.val.obj 0)).left ↦
        (⟨σ.val, y⟩ : (simplicialReplacement Y).obj n)) :=
      @continuous_sigmaMk ((nerve I).obj n) (fun τ ↦ (Y.obj (τ.obj 0)).left) _ σ.val
    exact hf.subtype_mk (fun _ ↦ σ.property)

/-- Cut map `⦋d⦌ ⟶ ⦋d + 1⦌` sending `α = 0` positions to `k.castSucc` and `α = 1` positions
to `Fin.last (d + 1)`. -/
private def cutMap {d : ℕ} (α : (Δ[1] : SSet.{u}) _⦋d⦌) : ⦋d⦌ ⟶ ⦋d + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun k ↦ if (stdSimplex.objEquiv α).toOrderHom k = 0 then k.castSucc else Fin.last (d + 1),
     fun a b hab ↦ by
       by_cases ha : (stdSimplex.objEquiv α).toOrderHom a = 0
       · by_cases hb : (stdSimplex.objEquiv α).toOrderHom b = 0
         · simp only [ha, hb, ↓reduceIte]
           exact Fin.castSucc_le_castSucc_iff.mpr hab
         · simp only [ha, hb, ↓reduceIte]
           exact Fin.le_last _
       · have hb : (stdSimplex.objEquiv α).toOrderHom b ≠ 0 := by
           intro h0
           exact ha (le_antisymm (h0 ▸ (stdSimplex.objEquiv α).toOrderHom.monotone hab) (Fin.zero_le _))
         simp only [ha, hb, ↓reduceIte]
         exact le_rfl⟩

private theorem cutMap_naturality {r d : ℕ} (θ : ⦋r⦌ ⟶ ⦋d⦌) (α : (Δ[1] : SSet.{u}) _⦋d⦌) :
    cutMap ((Δ[1] : SSet.{u}).map θ.op α) ≫ AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌) =
      θ ≫ cutMap α := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext k
  have hα : (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ.op α)).toOrderHom k =
      (stdSimplex.objEquiv α).toOrderHom (θ.toOrderHom k) := rfl
  change (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom
      (if (stdSimplex.objEquiv ((Δ[1] : SSet.{u}).map θ.op α)).toOrderHom k = 0
        then k.castSucc else Fin.last (r + 1)) =
    if (stdSimplex.objEquiv α).toOrderHom (θ.toOrderHom k) = 0
      then (θ.toOrderHom k).castSucc else Fin.last (d + 1)
  rw [hα]
  by_cases h : (stdSimplex.objEquiv α).toOrderHom (θ.toOrderHom k) = 0
  · simp only [h, ↓reduceIte]
    exact joinPointMap_castSucc θ k
  · simp only [h, ↓reduceIte]
    exact joinPointMap_last θ

private theorem realizationPoint_zero_eq_realizedVertex {K : SSet.{u}} (v : K _⦋0⦌) :
    realizationPoint v stdSimplexZero = realizedVertex v := by
  let v₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  have hsub : realizationPoint v₀ stdSimplexZero = realizedVertex v₀ := by
    apply (⦋0⦌.toTopHomeo.{u}).injective
    exact (stdSimplexZero_unique _).trans (stdSimplexZero_unique _).symm
  have hnat1 := realizationPoint_naturality (SSet.yonedaEquiv.symm v) v₀ stdSimplexZero
  have hnat2 := realizedVertex_naturality (SSet.yonedaEquiv.symm v) v₀
  have hval : (SSet.yonedaEquiv.symm v).app (op ⦋0⦌) v₀ = v := by
    dsimp only [v₀]
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [hval] at hnat1 hnat2
  rw [← hnat1, hsub, hnat2]

/-- Continuous map `unitInterval → |Δ[1]|` sending `r` to the barycentric point `(1 - r, r)`. -/
private def unitIntervalToDelta1 : C(unitInterval, |(Δ[1] : SSet.{u})|) where
  toFun r := realizationPoint (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (appendWeight stdSimplexZero r)
  continuous_toFun :=
    (continuous_realizationPoint _).comp
      ((continuous_appendWeight 0).comp (continuous_const.prodMk continuous_id))

private theorem unitIntervalToDelta1_zero :
    (unitIntervalToDelta1.{u} : C(unitInterval, |(Δ[1] : SSet.{u})|)) 0 =
      realizedVertex (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  change realizationPoint (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (appendWeight stdSimplexZero 0) = _
  rw [appendWeight_zero, ← realizationPoint_map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)]
  have hv : (Δ[1] : SSet.{u}).map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm (0 : Fin 2) := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    fin_cases k
    rfl
  rw [hv]
  exact realizationPoint_zero_eq_realizedVertex _

private theorem unitIntervalToDelta1_one :
    (unitIntervalToDelta1.{u} : C(unitInterval, |(Δ[1] : SSet.{u})|)) 1 =
      realizedVertex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
  change realizationPoint (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) (appendWeight stdSimplexZero 1) = _
  rw [appendWeight_one, ← realizationPoint_map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)]
  have hv : (Δ[1] : SSet.{u}).map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).op
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    fin_cases k
    rfl
  rw [hv]
  exact realizationPoint_zero_eq_realizedVertex _

/-- Wrapper around `SSet.yonedaEquiv.symm` keeping the domain syntactically as `Δ[d]`. -/
private def simplexHom {K : SSet.{u}} {d : ℕ} (σ : K _⦋d⦌) : (Δ[d] : SSet.{u}) ⟶ K :=
  SSet.yonedaEquiv.symm σ

/-- Wrapper around `SSet.yonedaEquiv` keeping the domain syntactically as `Δ[d]`. -/
private def simplexOfHom {K : SSet.{u}} {d : ℕ} (g : (Δ[d] : SSet.{u}) ⟶ K) : K _⦋d⦌ :=
  SSet.yonedaEquiv g

private theorem simplexOfHom_comp_left {K : SSet.{u}} {r d : ℕ} (θ : ⦋r⦌ ⟶ ⦋d⦌)
    (g : (Δ[d] : SSet.{u}) ⟶ K) :
    simplexOfHom (SSet.stdSimplex.map θ ≫ g) = K.map θ.op (simplexOfHom g) := by
  unfold simplexOfHom
  exact (SSet.yonedaEquiv_naturality _ _).symm

private theorem simplexOfHom_comp_right {K L : SSet.{u}} {d : ℕ}
    (g : (Δ[d] : SSet.{u}) ⟶ K) (φ : K ⟶ L) :
    simplexOfHom (g ≫ φ) = φ.app (op ⦋d⦌) (simplexOfHom g) :=
  SSet.yonedaEquiv_comp g φ

private theorem simplexOfHom_simplexHom {K : SSet.{u}} {d : ℕ} (σ : K _⦋d⦌) :
    simplexOfHom (simplexHom σ) = σ :=
  Equiv.apply_symm_apply SSet.yonedaEquiv σ

private theorem simplexHom_map {K : SSet.{u}} {r d : ℕ} (θ : ⦋r⦌ ⟶ ⦋d⦌) (σ : K _⦋d⦌) :
    simplexHom (K.map θ.op σ) = SSet.stdSimplex.map θ ≫ simplexHom σ := by
  apply SSet.yonedaEquiv.injective
  change simplexOfHom (simplexHom (K.map θ.op σ)) =
    simplexOfHom (SSet.stdSimplex.map θ ≫ simplexHom σ)
  rw [simplexOfHom_simplexHom, simplexOfHom_comp_left, simplexOfHom_simplexHom]

private theorem eqToHom_comp_mid_comp {a a' b b' c c' : I}
    (ha : a = a') (ha' : a' = b) (f : b ⟶ b') (hb : b' = c) (hc : c = c') :
    eqToHom ha ≫ (eqToHom ha' ≫ f ≫ eqToHom hb) ≫ eqToHom hc =
      eqToHom (ha.trans ha') ≫ f ≫ eqToHom (hb.trans hc) := by
  subst ha ha' hb hc; simp

private theorem eqToHom_comp_mid_cancel_right {a a' b b' c : I}
    (ha : a = a') (ha' : a' = b) (f : b ⟶ b') (hb : b' = c) (hc : c = b') :
    eqToHom ha ≫ (eqToHom ha' ≫ f ≫ eqToHom hb) ≫ eqToHom hc =
      eqToHom (ha.trans ha') ≫ f := by
  subst ha ha' hb; simp

private theorem eqToHom_comp_three {a b c : I} (h1 : a = b) (h2 : b = c) (h3 : c = a) :
    (eqToHom h1 ≫ eqToHom h2) ≫ eqToHom h3 = 𝟙 a := by
  subst h1 h2; simp

private theorem eqToHom_comp_right_assoc {a b c d e : I}
    (h1 : a = b) (f : b ⟶ c) (h2 : c = d) (h3 : d = e) :
    (eqToHom h1 ≫ f ≫ eqToHom h2) ≫ eqToHom h3 =
      eqToHom h1 ≫ f ≫ eqToHom (h2.trans h3) := by
  subst h1 h2 h3; simp

private theorem eqToHom_cancel_and_trans {a b c c' d : I}
    (h0 : a = b) (f : b ⟶ c) (h1 : c = c') (h2 : c' = d) :
    eqToHom h0.symm ≫ (eqToHom h0 ≫ f ≫ eqToHom h1) ≫ eqToHom h2 =
      f ≫ eqToHom (h1.trans h2) := by
  subst h0 h1 h2; simp

private theorem composableArrows_map_congr {d : ℕ} (c : ComposableArrows I d)
    {i i' j j' : Fin (d + 1)} (hi : i = i') (hj : j = j') (hij : i ≤ j) (hij' : i' ≤ j') :
    c.map (homOfLE hij) =
      eqToHom (congrArg c.obj hi) ≫ c.map (homOfLE hij') ≫ eqToHom (congrArg c.obj hj).symm := by
  subst hi; subst hj; simp

section ConeCollapse

variable {A : (nerve I).Subcomplex}

/-- The apex object `j : I` of a simplicial right cone `q : A^▷ ⟶ nerve I`. -/
private def coneApex (q : simplicialRightCone A.toSSet ⟶ nerve I) : I :=
  nerveEquiv (q.app (op ⦋0⦌) (simplicialRightConeVertex A.toSSet))

/-- The `(d + 1)`-simplex in `nerve I` obtained by coning a `d`-simplex `σ : A _⦋d⦌`
using `q : A^▷ ⟶ nerve I`. -/
private def coneSimplex (q : simplicialRightCone A.toSSet ⟶ nerve I) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) : (nerve I) _⦋d + 1⦌ :=
  simplexOfHom
    ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q)

private theorem iso_inv_comp_eq_comp_inv {C : Type*} [Category C] {W X Y Z : C}
    (e₁ : W ≅ X) (e₂ : Y ≅ Z) (f : W ⟶ Y) (g : X ⟶ Z) (h : f ≫ e₂.hom = e₁.hom ≫ g) :
    e₁.inv ≫ f = g ≫ e₂.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

private theorem coneSimplex_map (q : simplicialRightCone A.toSSet ⟶ nerve I) {r d : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋d⦌) (σ : A.toSSet _⦋d⦌) :
    coneSimplex q (A.toSSet.map θ.op σ) =
      (nerve I).map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).op (coneSimplex q σ) := by
  have hnat0 : simplicialRightConeFunctor.map (SSet.stdSimplex.map θ) ≫
      (simplicialJoinStdIso d 0).hom =
      (simplicialJoinStdIso r 0).hom ≫
        SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) := by
    simpa [simplicialRightConeFunctor] using simplicialJoinStdIso_naturality.{u} θ (𝟙 ⦋0⦌)
  have hnat : (simplicialJoinStdIso r 0).inv ≫
      simplicialRightConeFunctor.map (SSet.stdSimplex.map θ) =
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
        (simplicialJoinStdIso d 0).inv :=
    iso_inv_comp_eq_comp_inv (simplicialJoinStdIso r 0) (simplicialJoinStdIso d 0) _ _ hnat0
  have hmap : simplicialRightConeFunctor.map (simplexHom (A.toSSet.map θ.op σ)) =
      simplicialRightConeFunctor.map (SSet.stdSimplex.map θ) ≫
        simplicialRightConeFunctor.map (simplexHom σ) :=
    (congrArg simplicialRightConeFunctor.map (simplexHom_map θ σ)).trans
      (simplicialRightConeFunctor.map_comp _ _)
  have hmor : (simplicialJoinStdIso r 0).inv ≫
      simplicialRightConeFunctor.map (simplexHom (A.toSSet.map θ.op σ)) ≫ q =
      SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
        ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) :=
    calc (simplicialJoinStdIso r 0).inv ≫
          simplicialRightConeFunctor.map (simplexHom (A.toSSet.map θ.op σ)) ≫ q
        = (simplicialJoinStdIso r 0).inv ≫
            (simplicialRightConeFunctor.map (SSet.stdSimplex.map θ) ≫
              simplicialRightConeFunctor.map (simplexHom σ)) ≫ q :=
            congrArg (fun x ↦ (simplicialJoinStdIso r 0).inv ≫ x ≫ q) hmap
      _ = ((simplicialJoinStdIso r 0).inv ≫
            simplicialRightConeFunctor.map (SSet.stdSimplex.map θ)) ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            (congrArg ((simplicialJoinStdIso r 0).inv ≫ ·) (Category.assoc _ _ _)).trans
              (Category.assoc _ _ _).symm
      _ = (SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
            (simplicialJoinStdIso d 0).inv) ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            congrArg (· ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) hnat
      _ = SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)) ≫
            ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) :=
            Category.assoc _ _ _
  exact (congrArg simplexOfHom hmor).trans (simplexOfHom_comp_left _ _)

private theorem coneSimplex_inl (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) :
    (nerve I).map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌).op (coneSimplex q σ) = σ.val := by
  have hinl : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫
      (simplicialJoinStdIso d 0).inv = simplicialJoinInl (Δ[d] : SSet.{u}) Δ[0] :=
    (Iso.comp_inv_eq _).mpr (simplicialJoinStdIso_inl.{u} d 0).symm
  have hdiag : simplicialJoinInl (Δ[d] : SSet.{u}) Δ[0] ≫
      simplicialRightConeFunctor.map (simplexHom σ) =
      simplexHom σ ≫ simplicialRightConeDiagram.app A.toSSet :=
    (simplicialRightConeDiagram.naturality (simplexHom σ)).symm
  have hmor : SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫
      ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) =
      simplexHom σ ≫ A.ι :=
    calc SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫
          ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q)
        = (SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋d⦌ ⦋0⦌) ≫
            (simplicialJoinStdIso d 0).inv) ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            (Category.assoc _ _ _).symm
      _ = simplicialJoinInl (Δ[d] : SSet.{u}) Δ[0] ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            congrArg (· ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) hinl
      _ = (simplicialJoinInl (Δ[d] : SSet.{u}) Δ[0] ≫
            simplicialRightConeFunctor.map (simplexHom σ)) ≫ q :=
            (Category.assoc _ _ _).symm
      _ = (simplexHom σ ≫ simplicialRightConeDiagram.app A.toSSet) ≫ q :=
            congrArg (· ≫ q) hdiag
      _ = simplexHom σ ≫ (simplicialRightConeDiagram.app A.toSSet ≫ q) :=
            Category.assoc _ _ _
      _ = simplexHom σ ≫ A.ι := congrArg (simplexHom σ ≫ ·) hq
  exact (simplexOfHom_comp_left _ _).symm.trans
    ((congrArg simplexOfHom hmor).trans (by
      rw [simplexOfHom_comp_right, simplexOfHom_simplexHom]; rfl))

private theorem coneSimplex_inr (q : simplicialRightCone A.toSSet ⟶ nerve I) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) :
    (nerve I).map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌).op (coneSimplex q σ) =
      ComposableArrows.mk₀ (coneApex q) := by
  have hinr : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌) ≫
      (simplicialJoinStdIso d 0).inv = simplicialJoinInr (Δ[d] : SSet.{u}) Δ[0] :=
    (Iso.comp_inv_eq _).mpr (simplicialJoinStdIso_inr.{u} d 0).symm
  have hpt : simplicialJoinInr (Δ[d] : SSet.{u}) Δ[0] ≫
      simplicialRightConeFunctor.map (simplexHom σ) = simplicialRightConePoint.app A.toSSet :=
    (simplicialRightConePoint.naturality (simplexHom σ)).symm.trans (Category.id_comp _)
  have hmor : SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌) ≫
      ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) =
      simplicialRightConePoint.app A.toSSet ≫ q :=
    calc SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌) ≫
          ((simplicialJoinStdIso d 0).inv ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q)
        = (SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋d⦌ ⦋0⦌) ≫
            (simplicialJoinStdIso d 0).inv) ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            (Category.assoc _ _ _).symm
      _ = simplicialJoinInr (Δ[d] : SSet.{u}) Δ[0] ≫
            simplicialRightConeFunctor.map (simplexHom σ) ≫ q :=
            congrArg (· ≫ simplicialRightConeFunctor.map (simplexHom σ) ≫ q) hinr
      _ = (simplicialJoinInr (Δ[d] : SSet.{u}) Δ[0] ≫
            simplicialRightConeFunctor.map (simplexHom σ)) ≫ q :=
            (Category.assoc _ _ _).symm
      _ = simplicialRightConePoint.app A.toSSet ≫ q :=
            congrArg (· ≫ q) hpt
  exact (simplexOfHom_comp_left _ _).symm.trans
    ((congrArg simplexOfHom hmor).trans (by
      rw [simplexOfHom_comp_right]
      exact (Equiv.symm_apply_apply nerveEquiv _).symm))

private theorem coneSimplex_obj_castSucc (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) (k : Fin (d + 1)) :
    (coneSimplex q σ).obj k.castSucc = σ.val.obj k :=
  congrArg (fun τ : ComposableArrows I d ↦ τ.obj k) (coneSimplex_inl q hq σ)

private theorem coneSimplex_obj_last (q : simplicialRightCone A.toSSet ⟶ nerve I) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) :
    (coneSimplex q σ).obj (Fin.last (d + 1)) = coneApex q :=
  congrArg (fun τ : ComposableArrows I 0 ↦ τ.obj 0) (coneSimplex_inr q σ)

/-- The canonical cone leg `σ(0) ⟶ coneApex q` extracted from `q : A^▷ ⟶ nerve I`. -/
private def coneLeg (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) {d : ℕ}
    (σ : A.toSSet _⦋d⦌) : σ.val.obj 0 ⟶ coneApex q :=
  eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
    (coneSimplex q σ).map (homOfLE (Fin.zero_le (Fin.last (d + 1)))) ≫
    eqToHom (coneSimplex_obj_last q σ)

private theorem coneLeg_naturality (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) {r d : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋d⦌) (σ : A.toSSet _⦋d⦌) :
    σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫ coneLeg q hq (A.toSSet.map θ.op σ) =
      coneLeg q hq σ := by
  unfold coneLeg
  have hcm := coneSimplex_map q θ σ
  have h1 : eqToHom (coneSimplex_obj_castSucc q hq σ 0) ≫
      σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
      eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm =
      (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) := by
    have hinl := coneSimplex_inl q hq σ
    have hfun : ∀ {τ : ComposableArrows I d} (e : τ = σ.val),
        eqToHom (congrArg (fun c : ComposableArrows I d ↦ c.obj 0) e) ≫
          σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
          eqToHom (congrArg (fun c : ComposableArrows I d ↦ c.obj (θ.toOrderHom 0)) e).symm =
          τ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) := by
      rintro τ rfl; simp
    exact hfun hinl
  have h2 : eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map θ.op σ) 0).symm ≫
      (coneSimplex q (A.toSSet.map θ.op σ)).map (homOfLE (Fin.zero_le (Fin.last (r + 1)))) ≫
      eqToHom (coneSimplex_obj_last q (A.toSSet.map θ.op σ)) =
      eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
      (coneSimplex q σ).map
        (homOfLE (show (θ.toOrderHom 0).castSucc ≤ Fin.last (d + 1) from Fin.le_last _)) ≫
      eqToHom (coneSimplex_obj_last q σ) := by
    have hfun : ∀ {τ : ComposableArrows I (r + 1)} (e : τ =
          (nerve I).map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).op (coneSimplex q σ))
        (h0 : τ.obj 0 = σ.val.obj (θ.toOrderHom 0)) (hL : τ.obj (Fin.last (r + 1)) = coneApex q),
        eqToHom h0.symm ≫ τ.map (homOfLE (Fin.zero_le (Fin.last (r + 1)))) ≫ eqToHom hL =
        eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
        (coneSimplex q σ).map
          (homOfLE (show (θ.toOrderHom 0).castSucc ≤ Fin.last (d + 1) from Fin.le_last _)) ≫
        eqToHom (coneSimplex_obj_last q σ) := by
      rintro τ rfl h0 hL
      have hcast0 : (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom 0 =
          (θ.toOrderHom 0).castSucc := joinPointMap_castSucc θ 0
      have hcastL : (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).toOrderHom (Fin.last (r + 1)) =
          Fin.last (d + 1) := joinPointMap_last θ
      have hmap : ((nerve I).map (AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)).op
            (coneSimplex q σ)).map (homOfLE (Fin.zero_le (Fin.last (r + 1)))) =
          eqToHom (congrArg (coneSimplex q σ).obj hcast0) ≫
            (coneSimplex q σ).map (homOfLE (Fin.le_last _)) ≫
            eqToHom (congrArg (coneSimplex q σ).obj hcastL).symm :=
        composableArrows_map_congr (coneSimplex q σ) hcast0 hcastL _ _
      exact (congrArg (fun g ↦ eqToHom h0.symm ≫ g ≫ eqToHom hL) hmap).trans
        (eqToHom_comp_mid_comp _ _ _ _ _)
    exact hfun hcm (coneSimplex_obj_castSucc q hq (A.toSSet.map θ.op σ) 0)
      (coneSimplex_obj_last q (A.toSSet.map θ.op σ))
  rw [h2]
  have h1' : σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
      eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm =
      eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) := by
    have h1a := congrArg (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ ·) h1
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h1a
    exact h1a
  rw [← Category.assoc, h1', Category.assoc, ← Category.assoc ((coneSimplex q σ).map _),
    ← (coneSimplex q σ).map_comp]
  rfl

/-- Collapse map `T_A(Y) ⟶ Y(coneApex q)` over `X` induced by a right cone `q : A^▷ ⟶ nerve I`. -/
private def thinBarCollapse (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X) :
    thinBarSub Y A ⟶ Y.obj (coneApex q) := by
  let E_A := labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A
  let gSig : ∀ n : SimplexCategory,
      (Σ σ : A.toSSet.obj (op n), (Y.obj (σ.val.obj 0)).left) → (Y.obj (coneApex q)).left :=
    fun n p ↦ (Y.map (coneLeg q hq (d := n.len) p.1)).left p.2
  have hgSig_cont : ∀ n : SimplexCategory, Continuous (gSig n) := fun n ↦
    continuous_sigma fun σ ↦ (Y.map (coneLeg q hq (d := n.len) σ)).left.hom.continuous
  let g : ∀ n : SimplexCategory, E_A.obj (op n) → (Y.obj (coneApex q)).left :=
    fun n ↦ gSig n ∘ labeledSimplicialReplacementHomeomorph Y A (op n)
  have hg_cont : ∀ n : SimplexCategory, Continuous (g n) := fun n ↦
    (hgSig_cont n).comp (labeledSimplicialReplacementHomeomorph Y A (op n)).continuous
  let f : ThinRealizationChart E_A → (Y.obj (coneApex q)).left := fun c ↦ g c.1 c.2.1
  have hf_cont : Continuous f := continuous_sigma fun n ↦ (hg_cont n).comp continuous_fst
  have hf_rel : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (e : E_A.obj (op n))
      (w : StdSimplex ℝ (Fin (m.len + 1))),
      f ⟨m, E_A.map θ.op e, w⟩ = f ⟨n, e, w.map θ.toOrderHom⟩ := by
    rintro ⟨r⟩ ⟨d⟩ θ e _
    change (Y.map (coneLeg q hq (A.toSSet.map θ.op ⟨e.val.1, e.property⟩))).left
        ((Y.map (e.val.1.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).left e.val.2) =
      (Y.map (coneLeg q hq ⟨e.val.1, e.property⟩)).left e.val.2
    have hcomp := congrArg (fun u : e.val.1.obj 0 ⟶ coneApex q ↦ (Y.map u).left e.val.2)
      (coneLeg_naturality q hq θ ⟨e.val.1, e.property⟩)
    exact (ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_comp _ _)) e.val.2).symm.trans
      hcomp
  exact Over.homMk
    (TopCat.ofHom (X := (thinBarSub Y A).left) (Y := (Y.obj (coneApex q)).left)
      (thinRealizationDesc f hf_cont hf_rel))
    (TopCat.Hom.ext (ContinuousMap.ext fun z ↦ by
      induction z using Quotient.inductionOn with
      | h c =>
        rcases c with ⟨⟨d⟩, ⟨⟨σ, y⟩, hσ⟩, w⟩
        exact ConcreteCategory.congr_hom (Over.w (Y.map (coneLeg q hq ⟨σ, hσ⟩))) y))

/-- Simplicial collapse map `D_A(K) ⟶ K(coneApex q)` induced by `q : A^▷ ⟶ nerve I`. -/
private def diagBarCollapse (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (K : I ⥤ SSet.{u}) :
    diagBarSub K A ⟶ K.obj (coneApex q) where
  app n := ↾fun p ↦ (K.map (coneLeg q hq p.1)).app n p.2
  naturality m n f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨σ, s⟩
    change (K.map (coneLeg q hq (A.toSSet.map f σ))).app n
        ((K.map (σ.val.map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))).app n
          ((K.obj (σ.val.obj 0)).map f s)) =
      (K.obj (coneApex q)).map f ((K.map (coneLeg q hq σ)).app m s)
    have hnat := ConcreteCategory.congr_hom ((K.map (coneLeg q hq σ)).naturality f) s
    change (K.map (coneLeg q hq σ)).app n ((K.obj (σ.val.obj 0)).map f s) =
      (K.obj (coneApex q)).map f ((K.map (coneLeg q hq σ)).app m s) at hnat
    rw [← hnat]
    have hcomp := congrArg
      (fun g : σ.val.obj 0 ⟶ coneApex q ↦ (K.map g).app n ((K.obj (σ.val.obj 0)).map f s))
      (coneLeg_naturality q hq f.unop σ)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (K.map_comp _ _) n) _).symm.trans hcomp

/-- Exact collapse square: `barComparisonSub` intertwines `diagBarCollapse` and
`thinBarCollapse` strictly. -/
private theorem barComparisonSub_collapse (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X) :
    barComparisonSub Y A ≫ relativeSingularPostcomp (thinBarCollapse q hq Y) ⊤ =
      diagBarCollapse q hq (relativeSectionDiagram Y) := by
  ext n ⟨σ, s⟩
  apply Subtype.ext
  ext z
  rfl

private theorem barComparisonSubAdjoint_collapse [LocallyCompactSpace X]
    (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X) :
    (overSectionsMap (thinBarCollapse q hq Y)).comp (barComparisonSubAdjoint Y A) =
      (stageAdjoint (Y.obj (coneApex q))).comp
        (show C(|diagBarSub (relativeSectionDiagram Y) A|,
            |relativeSingularSet (Y.obj (coneApex q)) ⊤|) from
          (toTop.map (diagBarCollapse q hq (relativeSectionDiagram Y))).hom) := by
  unfold barComparisonSubAdjoint
  have hnat := stageAdjoint_naturality (thinBarCollapse q hq Y)
  have h : (toTop.map (relativeSingularPostcomp (thinBarCollapse q hq Y) ⊤)).hom.comp
      (toTop.map (barComparisonSub Y A)).hom =
      (show C(|diagBarSub (relativeSectionDiagram Y) A|,
          |relativeSingularSet (Y.obj (coneApex q)) ⊤|) from
        (toTop.map (diagBarCollapse q hq (relativeSectionDiagram Y))).hom) := by
    have h' : toTop.map (barComparisonSub Y A) ≫
        toTop.map (relativeSingularPostcomp (thinBarCollapse q hq Y) ⊤) =
        toTop.map (diagBarCollapse q hq (relativeSectionDiagram Y)) := by
      rw [← toTop.map_comp, barComparisonSub_collapse]; rfl
    exact congrArg TopCat.Hom.hom h'
  exact (ContinuousMap.comp_assoc _ _ _).symm.trans
    ((congrArg (fun f ↦ f.comp (toTop.map (barComparisonSub Y A)).hom) hnat).trans
      ((ContinuousMap.comp_assoc _ _ _).trans
        (congrArg (stageAdjoint (Y.obj (coneApex q))).comp h)))

/-- Over-`X` topological homotopy `T_A(Y) × [0, 1] → T_I(Y)` from `thinBarSubIncl` to
`thinBarCollapse ≫ thinBarStageIncl (coneApex q)`. -/
private def thinBarCollapseHomotopy (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X) :
    Family (thinBarSub Y A).hom.hom (thinBar Y).hom.hom unitInterval := by
  let E_A := labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A
  let mkA := thinRealizationMk E_A
  let mkI := thinRealizationMk (simplicialReplacement Y)
  let Fchart : ThinRealizationChart E_A × unitInterval → (thinBar Y).left := fun p ↦
    let n := p.1.1
    let σ : A.toSSet _⦋n.len⦌ := ⟨p.1.2.1.val.1, p.1.2.1.property⟩
    let y : (Y.obj ((coneSimplex q σ).obj 0)).left :=
      (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left p.1.2.1.val.2
    mkI ⟨⦋n.len + 1⦌, ⟨coneSimplex q σ, y⟩, appendWeight p.1.2.2 p.2⟩
  have hFchart_cont : Continuous Fchart := by
    let swap1 : (ThinRealizationChart E_A) × unitInterval ≃ₜ
        Σ n : SimplexCategory, (E_A.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × unitInterval :=
      { toFun := fun p ↦ ⟨p.1.1, (p.1.2, p.2)⟩
        invFun := fun p ↦ (⟨p.1, p.2.1⟩, p.2.2)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := by
          refine continuous_def.mpr fun U hU ↦ ?_
          rw [isOpen_sigma_iff] at hU
          have hpre : (fun p : ThinRealizationChart E_A × unitInterval ↦
              (⟨p.1.1, (p.1.2, p.2)⟩ : Σ n : SimplexCategory,
                (E_A.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × unitInterval)) ⁻¹' U =
              ⋃ n : SimplexCategory,
                (Prod.map
                  (Sigma.mk (α := SimplexCategory)
                    (β := fun m ↦ E_A.obj (op m) × StdSimplex ℝ (Fin (m.len + 1))) n)
                  (id : unitInterval → unitInterval)) ''
                  ((Sigma.mk (α := SimplexCategory)
                    (β := fun m ↦ (E_A.obj (op m) × StdSimplex ℝ (Fin (m.len + 1))) × unitInterval)
                    n) ⁻¹' U) := by
            ext ⟨⟨n, a⟩, r⟩
            simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
            constructor
            · intro h; exact ⟨n, (a, r), h, rfl⟩
            · rintro ⟨m, ⟨a', r'⟩, hm, hEq⟩
              obtain ⟨h1, rfl⟩ := Prod.mk.inj hEq
              obtain ⟨rfl, h2⟩ := Sigma.mk.inj h1
              cases eq_of_heq h2
              exact hm
          rw [hpre]
          refine isOpen_iUnion fun n ↦ ?_
          have hopenEmb : IsOpenEmbedding
              (Prod.map
                (Sigma.mk (α := SimplexCategory)
                  (β := fun m ↦ E_A.obj (op m) × StdSimplex ℝ (Fin (m.len + 1))) n)
                (id : unitInterval → unitInterval)) :=
            (IsOpenEmbedding.sigmaMk (i := n)).prodMap IsOpenEmbedding.id
          exact hopenEmb.isOpenMap _ (hU n)
        continuous_invFun := continuous_sigma fun n ↦
          ((@continuous_sigmaMk SimplexCategory
            (fun m ↦ E_A.obj (op m) × StdSimplex ℝ (Fin (m.len + 1))) _ n).comp
            continuous_fst).prodMk continuous_snd }
    have hcomp : Fchart = (fun p : Σ n : SimplexCategory,
        (E_A.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × unitInterval ↦
        let σ : A.toSSet _⦋p.1.len⦌ := ⟨p.2.1.1.val.1, p.2.1.1.property⟩
        let y : (Y.obj ((coneSimplex q σ).obj 0)).left :=
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left p.2.1.1.val.2
        mkI ⟨⦋p.1.len + 1⦌, ⟨coneSimplex q σ, y⟩, appendWeight p.2.1.2 p.2.2⟩) ∘ swap1 := rfl
    rw [hcomp]
    refine (continuous_sigma fun n ↦ ?_).comp swap1.continuous
    have h1 : Continuous (fun p : (Σ σ : A.toSSet.obj (op n), (Y.obj (σ.val.obj 0)).left) ↦
        (⟨coneSimplex q p.1,
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq p.1 0).symm)).left p.2⟩ :
          (simplicialReplacement Y).obj (op ⦋n.len + 1⦌))) :=
      continuous_sigma fun σ ↦
        (continuous_sigmaMk (i := coneSimplex q σ)).comp
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left.hom.continuous
    have h1' : Continuous (fun a : (E_A.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × unitInterval ↦
        (⟨coneSimplex q ⟨a.1.1.val.1, a.1.1.property⟩,
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq ⟨a.1.1.val.1, a.1.1.property⟩ 0).symm)).left
            a.1.1.val.2⟩ :
          (simplicialReplacement Y).obj (op ⦋n.len + 1⦌))) :=
      (h1.comp (labeledSimplicialReplacementHomeomorph Y A (op n)).continuous).comp
        (continuous_fst.comp continuous_fst)
    have h2 : Continuous (fun a : (E_A.obj (op n) × StdSimplex ℝ (Fin (n.len + 1))) × unitInterval ↦
        appendWeight a.1.2 a.2) :=
      (continuous_appendWeight n.len).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_thinRealizationMk _).comp
      ((continuous_sigmaMk (i := ⦋n.len + 1⦌)).comp (h1'.prodMk h2))
  have hFchart_rel : ∀ {m n : SimplexCategory} (θ : m ⟶ n) (e : E_A.obj (op n))
      (w : StdSimplex ℝ (Fin (m.len + 1))) (r : unitInterval),
      Fchart (⟨m, E_A.map θ.op e, w⟩, r) = Fchart (⟨n, e, w.map θ.toOrderHom⟩, r) := by
    intro m n θ e w r
    let σ : A.toSSet _⦋n.len⦌ := ⟨e.val.1, e.property⟩
    let σ' : A.toSSet _⦋m.len⦌ := A.toSSet.map θ.op σ
    let θ1 : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ := AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)
    let y : (Y.obj ((coneSimplex q σ).obj 0)).left :=
      (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2
    have hrel := thinRealizationMk_rel (simplicialReplacement Y) θ1 ⟨coneSimplex q σ, y⟩
      (appendWeight w r)
    rw [← appendWeight_map θ w r] at hrel
    refine Eq.trans ?_ hrel
    dsimp only [Fchart]
    congr 1
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    refine Sigma.ext (coneSimplex_map q θ σ) ?_
    -- Transport of coefficients along the chain equality `coneSimplex_map q θ σ`.
    have hcast : ∀ {τ : ComposableArrows I (m.len + 1)}
        (hτ : τ = (nerve I).map θ1.op (coneSimplex q σ))
        (h0 : τ.obj 0 = σ'.val.obj 0),
        HEq ((Y.map (eqToHom h0.symm)).left
              ((Y.map (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).left e.val.2))
            ((Y.map ((coneSimplex q σ).map (homOfLE (Fin.zero_le (θ1.toOrderHom 0))))).left y) := by
      rintro τ rfl h0
      apply heq_of_eq
      change (Y.map (eqToHom h0.symm)).left
          ((Y.map (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).left e.val.2) =
        (Y.map ((coneSimplex q σ).map (homOfLE (Fin.zero_le (θ1.toOrderHom 0))))).left
          ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2)
      have heq_arr : σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫ eqToHom h0.symm =
          eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
            (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ1.toOrderHom 0))) := by
        have hinl := coneSimplex_inl q hq σ
        have hθ0 : θ1.toOrderHom 0 = (θ.toOrderHom 0).castSucc := joinPointMap_castSucc θ 0
        have hfun : ∀ {c : ComposableArrows I n.len} (ec : c = σ.val),
            eqToHom (congrArg (fun a : ComposableArrows I n.len ↦ a.obj 0) ec) ≫
              σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
              eqToHom (congrArg (fun a : ComposableArrows I n.len ↦ a.obj (θ.toOrderHom 0)) ec).symm =
              c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) := by
          rintro c rfl; simp
        have hstep := hfun hinl
        have hstep2 : (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) ≫
            eqToHom (congrArg (coneSimplex q σ).obj hθ0.symm) =
            (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ1.toOrderHom 0))) := by
          have hc := composableArrows_map_congr (coneSimplex q σ) (rfl : (0 : Fin (n.len + 2)) = 0)
            hθ0.symm (Fin.zero_le (θ.toOrderHom 0).castSucc) (Fin.zero_le (θ1.toOrderHom 0))
          simpa only [eqToHom_refl, Category.id_comp, Category.comp_id, eqToHom_trans,
            Category.assoc] using
            congrArg (· ≫ eqToHom (congrArg (coneSimplex q σ).obj hθ0.symm)) hc
        have hstep3 := congrArg (fun a ↦ eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ a ≫
            eqToHom (congrArg (coneSimplex q σ).obj hθ0.symm)) hstep
        have hstep4 : eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
            (eqToHom (coneSimplex_obj_castSucc q hq σ 0) ≫
              σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
              eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm) ≫
            eqToHom (congrArg (coneSimplex q σ).obj hθ0.symm) =
            σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫ eqToHom h0.symm :=
          eqToHom_cancel_and_trans _ _ _ _
        have hstep5 : eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
            ((nerve I).map (AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋0⦌).op (coneSimplex q σ)).map
              (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
            eqToHom (congrArg (coneSimplex q σ).obj hθ0.symm) =
            eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
              (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ1.toOrderHom 0))) :=
          congrArg (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ ·) hstep2
        exact hstep4.symm.trans (hstep3.trans hstep5)
      have hY := congrArg (fun f : σ.val.obj 0 ⟶ ((nerve I).map θ1.op (coneSimplex q σ)).obj 0 ↦
          (Y.map f).left e.val.2) heq_arr
      exact (ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_comp _ _)) e.val.2).symm.trans
        (hY.trans (ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_comp _ _)) e.val.2))
    exact hcast (coneSimplex_map q θ σ) (coneSimplex_obj_castSucc q hq σ' 0)
  have hFchart_over : ∀ p : ThinRealizationChart E_A × unitInterval,
      (thinBar Y).hom (Fchart p) = (thinBarSub Y A).hom (mkA p.1) := by
    rintro ⟨⟨n, ⟨⟨σ, y⟩, hσ⟩, w⟩, r⟩
    change (Y.obj _).hom ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq ⟨σ, hσ⟩ 0).symm)).left y) =
      (Y.obj (σ.obj 0)).hom y
    exact ConcreteCategory.congr_hom (Over.w (Y.map _)) y
  have hconst : ∀ (a b : ThinRealizationChart E_A) (r : unitInterval),
      mkA a = mkA b → Fchart (a, r) = Fchart (b, r) := by
    intro a b r hEq
    have hrel : Relation.EqvGen (ThinRealizationStep E_A) a b := Quotient.exact hEq
    clear hEq
    induction hrel with
    | rel _ _ hr => cases hr; exact hFchart_rel _ _ _ r
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let H : (thinBarSub Y A).left × unitInterval → (thinBar Y).left := fun p ↦
    Quotient.liftOn p.1 (fun c ↦ Fchart (c, p.2)) (fun _ _ h ↦ hconst _ _ p.2 (Quotient.sound h))
  let Ffam : Family ((thinBarSub Y A).hom.hom.comp ⟨mkA, continuous_thinRealizationMk E_A⟩)
      (thinBar Y).hom.hom unitInterval :=
    ⟨⟨Fchart, hFchart_cont⟩, hFchart_over⟩
  exact descend (thinBarSub Y A).hom.hom (thinBar Y).hom.hom
    ⟨mkA, continuous_thinRealizationMk E_A⟩ (isQuotientMap_thinRealizationMk E_A)
    Ffam H (fun _ ↦ rfl)

private theorem thinBarCollapseHomotopy_mk (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X)
    (n : SimplexCategory)
    (e : (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A).obj (op n))
    (w : StdSimplex ℝ (Fin (n.len + 1))) (r : unitInterval) :
    (thinBarCollapseHomotopy q hq Y).val
        (thinRealizationMk _ ⟨n, e, w⟩, r) =
      thinRealizationMk (simplicialReplacement Y)
        ⟨⦋n.len + 1⦌,
          ⟨coneSimplex q ⟨e.val.1, e.property⟩,
            (Y.map (eqToHom (coneSimplex_obj_castSucc q hq ⟨e.val.1, e.property⟩ 0).symm)).left
              e.val.2⟩,
          appendWeight w r⟩ := rfl

private theorem thinBarCollapseHomotopy_zero (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X)
    (z : (thinBarSub Y A).left) :
    (thinBarCollapseHomotopy q hq Y).val (z, 0) = (thinBarSubIncl Y A).left z := by
  induction z using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨n, e, w⟩
    change (thinBarCollapseHomotopy q hq Y).val (thinRealizationMk _ ⟨n, e, w⟩, 0) =
      thinRealizationMk (simplicialReplacement Y) ⟨n, e.val, w⟩
    rw [thinBarCollapseHomotopy_mk, appendWeight_zero]
    let σ : A.toSSet _⦋n.len⦌ := ⟨e.val.1, e.property⟩
    have hrel := thinRealizationMk_rel (simplicialReplacement Y)
      (AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋0⦌)
      ⟨coneSimplex q σ,
        (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2⟩ w
    refine hrel.symm.trans ?_
    congr 1
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    refine Sigma.ext (coneSimplex_inl q hq σ) ?_
    have hcast : ∀ {τ : ComposableArrows I n.len} (hτ : τ = σ.val),
        HEq ((Y.map ((coneSimplex q σ).map
              (homOfLE (Fin.zero_le ((AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋0⦌).toOrderHom 0))))).left
              ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2))
            e.val.2 := by
      intro τ hτ
      have h1 : (coneSimplex q σ).map
          (homOfLE (Fin.zero_le ((AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋0⦌).toOrderHom 0))) =
          𝟙 ((coneSimplex q σ).obj 0) := by
        change (coneSimplex q σ).map (𝟙 (0 : Fin (n.len + 2))) = _
        exact (coneSimplex q σ).map_id 0
      have h1y : (Y.map ((coneSimplex q σ).map
            (homOfLE (Fin.zero_le ((AugmentedSimplexCategory.inl' ⦋n.len⦌ ⦋0⦌).toOrderHom 0))))).left
            ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2) =
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2 := by
        rw [h1]
        exact ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_id ((coneSimplex q σ).obj 0)))
          ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2)
      rw [h1y]
      have hgen : ∀ {a b : I} (hab : a = b) (v : (Y.obj b).left),
          HEq ((Y.map (eqToHom hab.symm)).left v) v := by
        rintro a _ rfl v
        simp
      exact hgen (coneSimplex_obj_castSucc q hq σ 0) e.val.2
    exact hcast (coneSimplex_inl q hq σ)

private theorem thinBarCollapseHomotopy_one (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X)
    (z : (thinBarSub Y A).left) :
    (thinBarCollapseHomotopy q hq Y).val (z, 1) =
      (thinBarStageIncl Y (coneApex q)).left ((thinBarCollapse q hq Y).left z) := by
  induction z using Quotient.inductionOn with
  | h c =>
    rcases c with ⟨n, e, w⟩
    change (thinBarCollapseHomotopy q hq Y).val (thinRealizationMk _ ⟨n, e, w⟩, 1) =
      thinRealizationMk (simplicialReplacement Y)
        ⟨⦋0⦌, ⟨ComposableArrows.mk₀ (coneApex q),
          (Y.map (coneLeg q hq ⟨e.val.1, e.property⟩)).left e.val.2⟩, stdSimplexZero⟩
    rw [thinBarCollapseHomotopy_mk, appendWeight_one]
    let σ : A.toSSet _⦋n.len⦌ := ⟨e.val.1, e.property⟩
    have hrel := thinRealizationMk_rel (simplicialReplacement Y)
      (AugmentedSimplexCategory.inr' ⦋n.len⦌ ⦋0⦌)
      ⟨coneSimplex q σ,
        (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2⟩ stdSimplexZero
    refine hrel.symm.trans ?_
    congr 1
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    refine Sigma.ext (coneSimplex_inr q σ) ?_
    have hgen : ∀ {a b : I} (hab : a = b) (v : (Y.obj a).left),
        HEq v ((Y.map (eqToHom hab)).left v) := by
      rintro a _ rfl v
      simp
    have hmid : (Y.map ((coneSimplex q σ).map
          (homOfLE (Fin.zero_le ((AugmentedSimplexCategory.inr' ⦋n.len⦌ ⦋0⦌).toOrderHom 0))))).left
          ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2) =
        (Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le (Fin.last (n.len + 1)))))).left e.val.2 := by
      rw [Y.map_comp]
      rfl
    change HEq ((Y.map ((coneSimplex q σ).map
          (homOfLE (Fin.zero_le ((AugmentedSimplexCategory.inr' ⦋n.len⦌ ⦋0⦌).toOrderHom 0))))).left
          ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm)).left e.val.2))
        ((Y.map (coneLeg q hq σ)).left e.val.2)
    rw [hmid]
    have hleg : (Y.map (coneLeg q hq σ)).left e.val.2 =
        (Y.map (eqToHom (coneSimplex_obj_last q σ))).left
          ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
            (coneSimplex q σ).map (homOfLE (Fin.zero_le (Fin.last (n.len + 1)))))).left e.val.2) := by
      unfold coneLeg
      rw [← Category.assoc, Y.map_comp]
      rfl
    rw [hleg]
    exact hgen (coneSimplex_obj_last q σ) _

/-- Continuous homotopy on section spaces `OverSections (thinBarSub Y A) → OverSections (thinBar Y)`
from `overSectionsMap (thinBarSubIncl Y A)` to
`(overSectionsMap (thinBarStageIncl Y (coneApex q))).comp (overSectionsMap (thinBarCollapse q hq Y))`. -/
private def thinBarCollapseSectionHomotopy [LocallyCompactSpace X]
    (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X) :
    (overSectionsMap (thinBarSubIncl Y A)).Homotopy
      ((overSectionsMap (thinBarStageIncl Y (coneApex q))).comp
        (overSectionsMap (thinBarCollapse q hq Y))) := by
  have heval_cont : Continuous (fun p : C(X, (thinBarSub Y A).left) × X ↦ p.1 p.2) :=
    (ContinuousMap.id C(X, (thinBarSub Y A).left)).uncurry.continuous
  let evalFam : Family (ContinuousMap.id X) (thinBar Y).hom.hom
      (unitInterval × OverSections (thinBarSub Y A)) :=
    ⟨⟨fun p ↦ (thinBarCollapseHomotopy q hq Y).val ((p.2.2.val p.1), p.2.1),
      (thinBarCollapseHomotopy q hq Y).val.continuous.comp
        ((heval_cont.comp
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).prodMk
              continuous_fst)).prodMk
          (continuous_fst.comp continuous_snd))⟩,
     fun p ↦ ((thinBarCollapseHomotopy q hq Y).property ((p.2.2.val p.1), p.2.1)).trans
       (p.2.2.property p.1)⟩
  exact
    { toContinuousMap := relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom evalFam
      map_zero_left := fun s ↦ by
        apply Subtype.ext
        ext x
        exact thinBarCollapseHomotopy_zero q hq Y (s.val x)
      map_one_left := fun s ↦ by
        apply Subtype.ext
        ext x
        exact thinBarCollapseHomotopy_one q hq Y (s.val x) }

/-- Simplicial collapse prism `Δ[1] ⊗ D_A(K) ⟶ D_I(K)` induced by `q : A^▷ ⟶ nerve I`. -/
private def diagBarCollapsePrism (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (K : I ⥤ SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ diagBarSub K A ⟶ diagBar K where
  app n := ↾fun p ↦
    let α : (Δ[1] : SSet.{u}) _⦋n.unop.len⦌ := p.1
    let σ : A.toSSet _⦋n.unop.len⦌ := p.2.1
    let s : (K.obj (σ.val.obj 0)) _⦋n.unop.len⦌ := p.2.2
    let τ : (nerve I) _⦋n.unop.len⦌ := (nerve I).map (cutMap α).op (coneSimplex q σ)
    let u : σ.val.obj 0 ⟶ τ.obj 0 :=
      eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α).toOrderHom 0)))
    ⟨τ, (K.map u).app n s⟩
  naturality := by
    rintro ⟨⟨d⟩⟩ ⟨⟨r⟩⟩ ⟨θ⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨α, ⟨σ, s⟩⟩
    let α' := (Δ[1] : SSet.{u}).map θ.op α
    let σ' := A.toSSet.map θ.op σ
    let θ1 : ⦋r + 1⦌ ⟶ ⦋d + 1⦌ := AugmentedSimplexCategory.tensorHomOf θ (𝟙 ⦋0⦌)
    have hτ : (nerve I).map (cutMap α').op (coneSimplex q σ') =
        (nerve I).map θ.op ((nerve I).map (cutMap α).op (coneSimplex q σ)) := by
      rw [coneSimplex_map q θ σ, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
        ← op_comp, ← op_comp, cutMap_naturality]
    refine Sigma.ext hτ ?_
    have hgen : ∀ {τ₁ τ₂ : ComposableArrows I r} (eτ : τ₁ = τ₂)
        (v₁ : (K.obj (τ₁.obj 0)) _⦋r⦌) (v₂ : (K.obj (τ₂.obj 0)) _⦋r⦌),
        (K.map (eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) eτ))).app (op ⦋r⦌) v₁ = v₂ →
        HEq v₁ v₂ := by
      rintro τ₁ _ rfl v₁ v₂ hv
      simp only [eqToHom_refl, K.map_id] at hv
      exact heq_of_eq hv
    refine hgen hτ _ _ ?_
    let u₀ : σ.val.obj 0 ⟶ ((nerve I).map (cutMap α).op (coneSimplex q σ)).obj 0 :=
      eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α).toOrderHom 0)))
    change (K.map (eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ))).app (op ⦋r⦌)
        ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
          (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0))))).app (op ⦋r⦌)
          ((K.map (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋r⦌)
            ((K.obj (σ.val.obj 0)).map θ.op s))) =
      (K.map (((nerve I).map (cutMap α).op (coneSimplex q σ)).map
          (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋r⦌)
        ((K.obj (((nerve I).map (cutMap α).op (coneSimplex q σ)).obj 0)).map θ.op
          ((K.map u₀).app (op ⦋d⦌) s))
    have hnatK := ConcreteCategory.congr_hom ((K.map u₀).naturality θ.op) s
    change (K.map u₀).app (op ⦋r⦌) ((K.obj (σ.val.obj 0)).map θ.op s) =
      (K.obj (((nerve I).map (cutMap α).op (coneSimplex q σ)).obj 0)).map θ.op
        ((K.map u₀).app (op ⦋d⦌) s) at hnatK
    rw [← hnatK]
    suffices harr :
        σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
          (eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
            (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0)))) ≫
          eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ) =
        u₀ ≫ ((nerve I).map (cutMap α).op (coneSimplex q σ)).map
          (homOfLE (Fin.zero_le (θ.toOrderHom 0))) by
      have hK := congrArg (fun f : σ.val.obj 0 ⟶
          ((nerve I).map θ.op ((nerve I).map (cutMap α).op (coneSimplex q σ))).obj 0 ↦
          (K.map f).app (op ⦋r⦌) ((K.obj (σ.val.obj 0)).map θ.op s)) harr
      have hl : (K.map (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
            (eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
              (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0)))) ≫
            eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ))).app (op ⦋r⦌)
            ((K.obj (σ.val.obj 0)).map θ.op s) =
          (K.map (eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ))).app (op ⦋r⦌)
            ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
              (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0))))).app (op ⦋r⦌)
              ((K.map (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋r⦌)
                ((K.obj (σ.val.obj 0)).map θ.op s))) := by
        rw [K.map_comp, K.map_comp]; rfl
      have hr : (K.map (u₀ ≫ ((nerve I).map (cutMap α).op (coneSimplex q σ)).map
            (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋r⦌)
            ((K.obj (σ.val.obj 0)).map θ.op s) =
          (K.map (((nerve I).map (cutMap α).op (coneSimplex q σ)).map
            (homOfLE (Fin.zero_le (θ.toOrderHom 0))))).app (op ⦋r⦌)
            ((K.map u₀).app (op ⦋r⦌) ((K.obj (σ.val.obj 0)).map θ.op s)) := by
        rw [K.map_comp]; rfl
      exact hl.symm.trans (hK.trans hr)
    have hcm := coneSimplex_map q θ σ
    have hθ0 : θ1.toOrderHom 0 = (θ.toOrderHom 0).castSucc := joinPointMap_castSucc θ 0
    have hcut0 : θ1.toOrderHom ((cutMap α').toOrderHom 0) = (cutMap α).toOrderHom (θ.toOrderHom 0) :=
      congrArg (fun f : ⦋r⦌ ⟶ ⦋d + 1⦌ ↦ f.toOrderHom 0) (cutMap_naturality θ α)
    have hstep1 : eqToHom (coneSimplex_obj_castSucc q hq σ 0) ≫
        σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm =
        (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) := by
      have hinl := coneSimplex_inl q hq σ
      have hfun : ∀ {c : ComposableArrows I d} (ec : c = σ.val),
          eqToHom (congrArg (fun a : ComposableArrows I d ↦ a.obj 0) ec) ≫
            σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
            eqToHom (congrArg (fun a : ComposableArrows I d ↦ a.obj (θ.toOrderHom 0)) ec).symm =
            c.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) := by
        rintro c rfl; simp
      exact hfun hinl
    have hstep2 : eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
        (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0))) ≫
        eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ) =
        eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
        (coneSimplex q σ).map (homOfLE (show (θ.toOrderHom 0).castSucc ≤
            (cutMap α).toOrderHom (θ.toOrderHom 0) by
          rw [← hθ0, ← hcut0]
          exact θ1.toOrderHom.monotone (Fin.zero_le _))) := by
      have hfun : ∀ {c : ComposableArrows I (r + 1)} (ec : c = (nerve I).map θ1.op (coneSimplex q σ))
          (e0 : c.obj 0 = σ'.val.obj 0)
          (e1 : c.obj ((cutMap α').toOrderHom 0) = (coneSimplex q σ).obj ((cutMap α).toOrderHom (θ.toOrderHom 0))),
          eqToHom e0.symm ≫ c.map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0))) ≫ eqToHom e1 =
          eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
            (coneSimplex q σ).map (homOfLE (show (θ.toOrderHom 0).castSucc ≤
              (cutMap α).toOrderHom (θ.toOrderHom 0) by
            rw [← hθ0, ← hcut0]
            exact θ1.toOrderHom.monotone (Fin.zero_le _))) := by
        rintro c rfl e0 e1
        have hm : ((nerve I).map θ1.op (coneSimplex q σ)).map
              (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0))) =
            eqToHom (congrArg (coneSimplex q σ).obj hθ0) ≫
            (coneSimplex q σ).map (homOfLE (show (θ.toOrderHom 0).castSucc ≤
                (cutMap α).toOrderHom (θ.toOrderHom 0) by
              rw [← hθ0, ← hcut0]
              exact θ1.toOrderHom.monotone (Fin.zero_le _))) ≫
            eqToHom (congrArg (coneSimplex q σ).obj hcut0).symm :=
          composableArrows_map_congr (coneSimplex q σ) hθ0 hcut0 _ _
        exact (congrArg (fun g ↦ eqToHom e0.symm ≫ g ≫ eqToHom e1) hm).trans
          (eqToHom_comp_mid_cancel_right _ _ _ _ _)
      exact hfun hcm (coneSimplex_obj_castSucc q hq σ' 0)
        (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ)
    have hL : σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        (eqToHom (coneSimplex_obj_castSucc q hq σ' 0).symm ≫
          (coneSimplex q σ').map (homOfLE (Fin.zero_le ((cutMap α').toOrderHom 0)))) ≫
        eqToHom (congrArg (fun c : ComposableArrows I r ↦ c.obj 0) hτ) =
        σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        (eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
          (coneSimplex q σ).map (homOfLE (show (θ.toOrderHom 0).castSucc ≤
            (cutMap α).toOrderHom (θ.toOrderHom 0) by
          rw [← hθ0, ← hcut0]
          exact θ1.toOrderHom.monotone (Fin.zero_le _)))) :=
      congrArg (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫ ·)
        ((Category.assoc _ _ _).trans hstep2)
    have hstep1' : σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm =
        eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) := by
      have h1a := congrArg (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ ·) hstep1
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at h1a
      exact h1a
    refine hL.trans ?_
    have hL2 : σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
        eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
          (coneSimplex q σ).map (homOfLE (show (θ.toOrderHom 0).castSucc ≤
            (cutMap α).toOrderHom (θ.toOrderHom 0) by
          rw [← hθ0, ← hcut0]
          exact θ1.toOrderHom.monotone (Fin.zero_le _))) =
        eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α).toOrderHom (θ.toOrderHom 0)))) := by
      calc σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
            eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm ≫
              (coneSimplex q σ).map (homOfLE _)
          = (σ.val.map (homOfLE (Fin.zero_le (θ.toOrderHom 0))) ≫
              eqToHom (coneSimplex_obj_castSucc q hq σ (θ.toOrderHom 0)).symm) ≫
              (coneSimplex q σ).map (homOfLE _) := (Category.assoc _ _ _).symm
        _ = (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
              (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc))) ≫
              (coneSimplex q σ).map (homOfLE _) := congrArg (· ≫ _) hstep1'
        _ = eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
              (coneSimplex q σ).map (homOfLE (Fin.zero_le (θ.toOrderHom 0).castSucc)) ≫
              (coneSimplex q σ).map (homOfLE _) := Category.assoc _ _ _
        _ = eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
              (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α).toOrderHom (θ.toOrderHom 0)))) :=
            congrArg (eqToHom _ ≫ ·) ((coneSimplex q σ).map_comp _ _).symm
    have hR2 : u₀ ≫ ((nerve I).map (cutMap α).op (coneSimplex q σ)).map
          (homOfLE (Fin.zero_le (θ.toOrderHom 0))) =
        eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α).toOrderHom (θ.toOrderHom 0)))) :=
      (Category.assoc _ _ _).trans
        (congrArg (eqToHom _ ≫ ·) ((coneSimplex q σ).map_comp _ _).symm)
    exact hL2.trans hR2.symm

private theorem diagBarCollapsePrism_zero (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (K : I ⥤ SSet.{u}) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (diagBarSub K A)) ≫
        diagBarCollapsePrism q hq K =
      diagBarSubIncl K A := by
  ext n ⟨σ, s⟩
  let α0 : (Δ[1] : SSet.{u}) _⦋n.unop.len⦌ :=
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) : diagBarSub K A ⟶ Δ[1]).app n ⟨σ, s⟩
  have hcut : cutMap α0 = AugmentedSimplexCategory.inl' ⦋n.unop.len⦌ ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    change (if (0 : Fin 2) = 0 then k.castSucc else Fin.last (n.unop.len + 1)) = k.castSucc
    simp
  have hτ : (nerve I).map (cutMap α0).op (coneSimplex q σ) = σ.val := by
    rw [hcut]
    exact coneSimplex_inl q hq σ
  change (⟨(nerve I).map (cutMap α0).op (coneSimplex q σ),
      (K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0))))).app n s⟩ :
      (diagBar K).obj n) = ⟨σ.val, s⟩
  refine Sigma.ext hτ ?_
  have hgen : ∀ {τ₁ τ₂ : ComposableArrows I n.unop.len} (eτ : τ₁ = τ₂)
      (v₁ : (K.obj (τ₁.obj 0)) _⦋n.unop.len⦌) (v₂ : (K.obj (τ₂.obj 0)) _⦋n.unop.len⦌),
      (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) eτ))).app n v₁ = v₂ →
      HEq v₁ v₂ := by
    rintro τ₁ _ rfl v₁ v₂ hv
    simp only [eqToHom_refl, K.map_id] at hv
    exact heq_of_eq hv
  refine hgen hτ _ _ ?_
  have hcut0 : (cutMap α0).toOrderHom 0 = (0 : Fin (n.unop.len + 2)) := by
    rw [hcut]; rfl
  have hm : (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0))) =
      eqToHom (congrArg (coneSimplex q σ).obj hcut0).symm := by
    have hc := composableArrows_map_congr (coneSimplex q σ) (rfl : (0 : Fin (n.unop.len + 2)) = 0)
      hcut0 (Fin.zero_le ((cutMap α0).toOrderHom 0)) (le_refl 0)
    have hid : (coneSimplex q σ).map (homOfLE (le_refl (0 : Fin (n.unop.len + 2)))) =
        𝟙 ((coneSimplex q σ).obj 0) := (coneSimplex q σ).map_id 0
    rw [hid] at hc
    simpa only [eqToHom_refl, Category.id_comp] using hc
  change (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n
      ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0))))).app n s) = s
  have hc : (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
      (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0)))) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ) = 𝟙 (σ.val.obj 0) :=
    (congrArg (fun f ↦ (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ f) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ)) hm).trans
      (eqToHom_comp_three _ _ _)
  have hK := congrArg (fun f : σ.val.obj 0 ⟶ σ.val.obj 0 ↦ (K.map f).app n s) hc
  have hl : (K.map ((eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
      (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0)))) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n s =
      (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n
        ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α0).toOrderHom 0))))).app n s) := by
    rw [K.map_comp]; rfl
  have hr : (K.map (𝟙 (σ.val.obj 0))).app n s = s := by rw [K.map_id]; rfl
  exact hl.symm.trans (hK.trans hr)

private theorem diagBarCollapsePrism_one (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (K : I ⥤ SSet.{u}) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (diagBarSub K A)) ≫
        diagBarCollapsePrism q hq K =
      diagBarCollapse q hq K ≫ diagBarStageIncl K (coneApex q) := by
  ext n ⟨σ, s⟩
  let α1 : (Δ[1] : SSet.{u}) _⦋n.unop.len⦌ :=
    (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : diagBarSub K A ⟶ Δ[1]).app n ⟨σ, s⟩
  have hcut : cutMap α1 =
      (n.unop.const ⦋0⦌ 0) ≫ AugmentedSimplexCategory.inr' ⦋n.unop.len⦌ ⦋0⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    change (if (1 : Fin 2) = 0 then k.castSucc else Fin.last (n.unop.len + 1)) =
      Fin.last (n.unop.len + 1)
    simp
  have hτ : (nerve I).map (cutMap α1).op (coneSimplex q σ) =
      (nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ (coneApex q)) := by
    rw [hcut, op_comp, Functor.map_comp_apply, coneSimplex_inr]
  change (⟨(nerve I).map (cutMap α1).op (coneSimplex q σ),
      (K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0))))).app n s⟩ :
      (diagBar K).obj n) =
    ⟨(nerve I).map (n.unop.const ⦋0⦌ 0).op (ComposableArrows.mk₀ (coneApex q)),
      (K.map (coneLeg q hq σ)).app n s⟩
  refine Sigma.ext hτ ?_
  have hgen : ∀ {τ₁ τ₂ : ComposableArrows I n.unop.len} (eτ : τ₁ = τ₂)
      (v₁ : (K.obj (τ₁.obj 0)) _⦋n.unop.len⦌) (v₂ : (K.obj (τ₂.obj 0)) _⦋n.unop.len⦌),
      (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) eτ))).app n v₁ = v₂ →
      HEq v₁ v₂ := by
    rintro τ₁ _ rfl v₁ v₂ hv
    simp only [eqToHom_refl, K.map_id] at hv
    exact heq_of_eq hv
  refine hgen hτ _ _ ?_
  have hcut0 : (cutMap α1).toOrderHom 0 = Fin.last (n.unop.len + 1) := by
    rw [hcut]; rfl
  have hm : (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0))) =
      (coneSimplex q σ).map (homOfLE (Fin.zero_le (Fin.last (n.unop.len + 1)))) ≫
        eqToHom (congrArg (coneSimplex q σ).obj hcut0).symm := by
    have hc := composableArrows_map_congr (coneSimplex q σ) (rfl : (0 : Fin (n.unop.len + 2)) = 0)
      hcut0 (Fin.zero_le ((cutMap α1).toOrderHom 0)) (Fin.zero_le (Fin.last (n.unop.len + 1)))
    simpa only [eqToHom_refl, Category.id_comp] using hc
  have hc : (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
      (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0)))) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ) =
      coneLeg q hq σ :=
    (congrArg (fun f ↦ (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫ f) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ)) hm).trans
      (eqToHom_comp_right_assoc _ _ _ _)
  change (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n
      ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
        (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0))))).app n s) =
    (K.map (coneLeg q hq σ)).app n s
  have hK := congrArg (fun f : σ.val.obj 0 ⟶ coneApex q ↦ (K.map f).app n s) hc
  have hl : (K.map ((eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
      (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0)))) ≫
      eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n s =
      (K.map (eqToHom (congrArg (fun c : ComposableArrows I n.unop.len ↦ c.obj 0) hτ))).app n
        ((K.map (eqToHom (coneSimplex_obj_castSucc q hq σ 0).symm ≫
          (coneSimplex q σ).map (homOfLE (Fin.zero_le ((cutMap α1).toOrderHom 0))))).app n s) := by
    rw [K.map_comp]; rfl
  exact hl.symm.trans hK

/-- Realized collapse homotopy `|D_A(K)| → |D_I(K)|` from `toTop.map (diagBarSubIncl K A)`
to `(toTop.map (diagBarStageIncl K (coneApex q))).comp (toTop.map (diagBarCollapse q hq K))`. -/
private def diagBarCollapseHomotopy (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (K : I ⥤ SSet.{u}) :
    (toTop.map (diagBarSubIncl K A)).hom.Homotopy
      ((toTop.map (diagBarStageIncl K (coneApex q))).hom.comp
        (toTop.map (diagBarCollapse q hq K)).hom) := by
  have : IsIso (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A)) :=
    isIso_prodComparison_stdSimplex_left 1 (diagBarSub K A)
  let invPC : (toTop.obj (Δ[1] : SSet.{u}) ⊗ toTop.obj (diagBarSub K A)) ⟶
      toTop.obj ((Δ[1] : SSet.{u}) ⊗ diagBarSub K A) :=
    inv (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A))
  let Hmap : C(unitInterval × |diagBarSub K A|, |diagBar K|) :=
    (toTop.map (diagBarCollapsePrism q hq K)).hom.comp
      (invPC.hom.comp (unitIntervalToDelta1.prodMap (ContinuousMap.id _)))
  have hinv_pt : ∀ (a : |(Δ[1] : SSet.{u}) ⊗ diagBarSub K A|)
      (r : unitInterval) (z : |diagBarSub K A|),
      toTop.map (fst (Δ[1] : SSet.{u}) (diagBarSub K A)) a = unitIntervalToDelta1 r →
      toTop.map (snd (Δ[1] : SSet.{u}) (diagBarSub K A)) a = z →
      invPC (unitIntervalToDelta1 r, z) = a := by
    intro a r z h1 h2
    have hpc : CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A) a =
        (unitIntervalToDelta1 r, z) := Prod.ext h1 h2
    rw [← hpc]
    exact ConcreteCategory.congr_hom
      (IsIso.hom_inv_id
        (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A))) a
  exact
    { toContinuousMap := Hmap
      map_zero_left := fun z ↦ by
        let i0 := lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (diagBarSub K A))
        have h1 : toTop.map (fst (Δ[1] : SSet.{u}) (diagBarSub K A)) (toTop.map i0 z) =
            unitIntervalToDelta1 0 := by
          rw [← toTop.map_comp_apply, lift_fst, toTop_const_apply, unitIntervalToDelta1_zero]
        have h2 : toTop.map (snd (Δ[1] : SSet.{u}) (diagBarSub K A)) (toTop.map i0 z) = z := by
          rw [← toTop.map_comp_apply, lift_snd, toTop.map_id]; rfl
        change toTop.map (diagBarCollapsePrism q hq K) (invPC (unitIntervalToDelta1 0, z)) = _
        rw [hinv_pt (toTop.map i0 z) 0 z h1 h2, ← toTop.map_comp_apply, diagBarCollapsePrism_zero]
      map_one_left := fun z ↦ by
        let i1 := lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (diagBarSub K A))
        have h1 : toTop.map (fst (Δ[1] : SSet.{u}) (diagBarSub K A)) (toTop.map i1 z) =
            unitIntervalToDelta1 1 := by
          rw [← toTop.map_comp_apply, lift_fst, toTop_const_apply, unitIntervalToDelta1_one]
        have h2 : toTop.map (snd (Δ[1] : SSet.{u}) (diagBarSub K A)) (toTop.map i1 z) = z := by
          rw [← toTop.map_comp_apply, lift_snd, toTop.map_id]; rfl
        change toTop.map (diagBarCollapsePrism q hq K) (invPC (unitIntervalToDelta1 1, z)) = _
        rw [hinv_pt (toTop.map i1 z) 1 z h1 h2, ← toTop.map_comp_apply, diagBarCollapsePrism_one,
          toTop.map_comp]
        rfl }

/-- **Basepoint transition path agreement**: at any realized vertex `v_A` of `D_A(K)`,
the path traced by `diagBarCollapseHomotopy` under `barComparisonAdjoint Y` coincides
pointwise with the path traced by `thinBarCollapseSectionHomotopy`. -/
private theorem basepointPath_agreement [LocallyCompactSpace X]
    (q : simplicialRightCone A.toSSet ⟶ nerve I)
    (hq : simplicialRightConeDiagram.app A.toSSet ≫ q = A.ι) (Y : I ⥤ Over X)
    (v : (diagBarSub (relativeSectionDiagram Y) A) _⦋0⦌) (r : unitInterval) :
    barComparisonAdjoint Y
        (diagBarCollapseHomotopy q hq (relativeSectionDiagram Y) (r, realizedVertex v)) =
      thinBarCollapseSectionHomotopy q hq Y
        (r, barComparisonSubAdjoint Y A (realizedVertex v)) := by
  let K := relativeSectionDiagram Y
  have : IsIso (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A)) :=
    isIso_prodComparison_stdSimplex_left 1 (diagBarSub K A)
  let invPC : (toTop.obj (Δ[1] : SSet.{u}) ⊗ toTop.obj (diagBarSub K A)) ⟶
      toTop.obj ((Δ[1] : SSet.{u}) ⊗ diagBarSub K A) :=
    inv (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A))
  let p1 : ((Δ[1] : SSet.{u}) ⊗ diagBarSub K A) _⦋1⦌ :=
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), (diagBarSub K A).map (⦋1⦌.const ⦋0⦌ 0).op v)
  let w1 : StdSimplex ℝ (Fin 2) := appendWeight stdSimplexZero r
  have h1 : toTop.map (fst (Δ[1] : SSet.{u}) (diagBarSub K A)) (realizationPoint p1 w1) =
      unitIntervalToDelta1 r := by
    rw [realizationPoint_naturality]; rfl
  have h2 : toTop.map (snd (Δ[1] : SSet.{u}) (diagBarSub K A)) (realizationPoint p1 w1) =
      realizedVertex v := by
    rw [realizationPoint_naturality]
    change realizationPoint ((diagBarSub K A).map (⦋1⦌.const ⦋0⦌ 0).op v) w1 = realizedVertex v
    rw [realizationPoint_map (⦋1⦌.const ⦋0⦌ 0),
      stdSimplexZero_unique (w1.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom)]
    exact realizationPoint_zero_eq_realizedVertex v
  have hinv : invPC (unitIntervalToDelta1 r, realizedVertex v) = realizationPoint p1 w1 := by
    have hpc : CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A)
        (realizationPoint p1 w1) = (unitIntervalToDelta1 r, realizedVertex v) := Prod.ext h1 h2
    rw [← hpc]
    exact ConcreteCategory.congr_hom
      (IsIso.hom_inv_id
        (CartesianMonoidalCategory.prodComparison toTop (Δ[1] : SSet.{u}) (diagBarSub K A))) _
  apply Subtype.ext
  ext x
  change (barComparisonAdjoint Y
      (toTop.map (diagBarCollapsePrism q hq K) (invPC (unitIntervalToDelta1 r, realizedVertex v)))).val x = _
  rw [hinv, realizationPoint_naturality, barComparisonAdjoint_realizationPoint]
  have hv_pt : realizedVertex v = realizationPoint v stdSimplexZero :=
    (realizationPoint_zero_eq_realizedVertex v).symm
  let ev : (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A).obj (op ⦋0⦌) :=
    ⟨⟨v.1.val, v.2.val (⟨x, trivial⟩, stdSimplexZero)⟩, v.1.property⟩
  have hrhs_pt : (barComparisonSubAdjoint Y A (realizedVertex v)).val x =
      thinRealizationMk
        (labeledSubspace (simplicialReplacement Y) (simplicialReplacementLabel Y) A)
        ⟨⦋0⦌, ev, stdSimplexZero⟩ := by
    rw [hv_pt]
    change (stageAdjoint (thinBarSub Y A)
      (toTop.map (barComparisonSub Y A) (realizationPoint v stdSimplexZero))).val x = _
    rw [realizationPoint_naturality, stageAdjoint_realizationPoint]
    rfl
  change _ = (thinBarCollapseHomotopy q hq Y).val
    ((barComparisonSubAdjoint Y A (realizedVertex v)).val x, r)
  rw [hrhs_pt, thinBarCollapseHomotopy_mk]
  let id1 : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have hcut_id : cutMap id1 ≫
      AugmentedSimplexCategory.tensorHomOf (⦋1⦌.const ⦋0⦌ 0) (𝟙 ⦋0⦌) = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    fin_cases k
    · change (AugmentedSimplexCategory.tensorHomOf (⦋1⦌.const ⦋0⦌ 0) (𝟙 ⦋0⦌)).toOrderHom
        (0 : Fin 2).castSucc = 0
      rw [joinPointMap_castSucc]
      rfl
    · change (AugmentedSimplexCategory.tensorHomOf (⦋1⦌.const ⦋0⦌ 0) (𝟙 ⦋0⦌)).toOrderHom
        (Fin.last 2) = Fin.last 1
      exact joinPointMap_last (⦋1⦌.const ⦋0⦌ 0)
  have hchain : (nerve I).map (cutMap id1).op
      (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)) = coneSimplex q v.1 := by
    rw [coneSimplex_map q (⦋1⦌.const ⦋0⦌ 0) v.1, ← Functor.map_comp_apply, ← op_comp,
      hcut_id, op_id]
    exact ConcreteCategory.congr_hom ((nerve I).map_id (op ⦋1⦌)) (coneSimplex q v.1)
  change thinRealizationMk (simplicialReplacement Y)
      ⟨⦋1⦌,
        ⟨(nerve I).map (cutMap id1).op
            (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)),
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1) 0).symm ≫
            (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)).map
              (homOfLE (Fin.zero_le ((cutMap id1).toOrderHom 0))))).left
            ((Y.map (v.1.val.map (𝟙 (0 : Fin 1)))).left
              (v.2.val (⟨x, trivial⟩, w1.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom)))⟩,
        w1⟩ =
    thinRealizationMk (simplicialReplacement Y)
      ⟨⦋1⦌,
        ⟨coneSimplex q v.1,
          (Y.map (eqToHom (coneSimplex_obj_castSucc q hq v.1 0).symm)).left
            (v.2.val (⟨x, trivial⟩, stdSimplexZero))⟩,
        w1⟩
  congr 1
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  refine Sigma.ext hchain ?_
  have hgen : ∀ {τ₁ τ₂ : ComposableArrows I 1} (eτ : τ₁ = τ₂)
      (a₁ : (Y.obj (τ₁.obj 0)).left) (a₂ : (Y.obj (τ₂.obj 0)).left),
      (Y.map (eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) eτ))).left a₁ = a₂ →
      HEq a₁ a₂ := by
    rintro τ₁ _ rfl a₁ a₂ ha
    simp only [eqToHom_refl, Y.map_id] at ha
    exact heq_of_eq ha
  refine hgen hchain _ _ ?_
  have hw0 : w1.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom = stdSimplexZero := stdSimplexZero_unique _
  change (Y.map (eqToHom _)).left
      ((Y.map (eqToHom _ ≫ (coneSimplex q _).map (homOfLE (Fin.zero_le _)))).left
        ((Y.map (v.1.val.map (𝟙 (0 : Fin 1)))).left
          (v.2.val (⟨x, trivial⟩, w1.map (⦋1⦌.const ⦋0⦌ 0).toOrderHom)))) =
    (Y.map (eqToHom (coneSimplex_obj_castSucc q hq v.1 0).symm)).left
      (v.2.val (⟨x, trivial⟩, stdSimplexZero))
  rw [v.1.val.map_id, Y.map_id, hw0]
  change (Y.map (eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) hchain))).left
      ((Y.map (eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1) 0).symm ≫
        (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)).map
          (homOfLE (Fin.zero_le ((cutMap id1).toOrderHom 0))))).left
        (v.2.val (⟨x, trivial⟩, stdSimplexZero))) =
    (Y.map (eqToHom (coneSimplex_obj_castSucc q hq v.1 0).symm)).left
      (v.2.val (⟨x, trivial⟩, stdSimplexZero))
  have hmap0 : (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)).map
      (homOfLE (Fin.zero_le ((cutMap id1).toOrderHom 0))) =
      𝟙 _ := by
    change (coneSimplex q _).map (𝟙 (0 : Fin 3)) = _
    exact (coneSimplex q _).map_id 0
  have heq_f : (eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1) 0).symm ≫
      (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)).map
        (homOfLE (Fin.zero_le ((cutMap id1).toOrderHom 0)))) ≫
      eqToHom (congrArg (fun c : ComposableArrows I 1 ↦ c.obj 0) hchain) =
      eqToHom (coneSimplex_obj_castSucc q hq v.1 0).symm := by
    have h1 : eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1) 0).symm ≫
        (coneSimplex q (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1)).map
          (homOfLE (Fin.zero_le ((cutMap id1).toOrderHom 0))) =
        eqToHom (coneSimplex_obj_castSucc q hq (A.toSSet.map (⦋1⦌.const ⦋0⦌ 0).op v.1) 0).symm :=
      (congrArg (eqToHom _ ≫ ·) hmap0).trans (Category.comp_id _)
    exact (congrArg (· ≫ eqToHom _) h1).trans (eqToHom_trans _ _)
  have hY := congrArg (fun f : v.1.val.obj 0 ⟶ (coneSimplex q v.1).obj 0 ↦
      (Y.map f).left (v.2.val (⟨x, trivial⟩, stdSimplexZero))) heq_f
  exact (ConcreteCategory.congr_hom (congrArg Over.Hom.left (Y.map_comp _ _)) _).symm.trans hY

end ConeCollapse

/-! #### Compact-parameter factorization lemmas and main weak-equivalence theorems -/

/-- Any continuous map from a compact parameter `P` into `OverSections (thinBar Y)`
factors continuously through `OverSections (thinBarSub Y A)` for some finite
subcomplex `A : (nerve I).Subcomplex`. -/
private theorem exists_finite_subbar_factor_sections [CompactSpace X] [T2Space X]
    (Y : I ⥤ Over X) {P : Type*} [TopologicalSpace P] [CompactSpace P]
    (g : C(P, OverSections (thinBar Y))) :
    ∃ (A : (nerve I).Subcomplex) (_ : A.toSSet.Finite)
      (gA : C(P, OverSections (thinBarSub Y A))),
      (overSectionsMap (thinBarSubIncl Y A)).comp gA = g := by
  let F := (relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom).symm g
  have hK : IsCompact (Set.range ((thinBarLabel Y).comp F.val)) :=
    isCompact_range ((thinBarLabel Y).continuous.comp F.val.continuous)
  obtain ⟨A, hAfin, hAK⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I) hK
  let hHomeo := thinBarSubHomeomorph Y A
  let FA : Family (ContinuousMap.id X) (thinBarSub Y A).hom.hom P :=
    ⟨⟨fun z ↦ hHomeo.symm ⟨F.val z, hAK ⟨z, rfl⟩⟩,
      hHomeo.symm.continuous.comp (F.val.continuous.subtype_mk _)⟩,
     fun z ↦ by
       change (thinBar Y).hom ((thinBarSubIncl Y A).left (hHomeo.symm ⟨F.val z, hAK ⟨z, rfl⟩⟩)) = z.1
       rw [← thinBarSubHomeomorph_apply, hHomeo.apply_symm_apply]
       exact F.property z⟩
  refine ⟨A, hAfin, relativeEquiv (ContinuousMap.id X) (thinBarSub Y A).hom.hom FA, ?_⟩
  ext p x
  change (thinBarSubIncl Y A).left (hHomeo.symm ⟨F.val (x, p), hAK ⟨(x, p), rfl⟩⟩) = (g p).val x
  rw [← thinBarSubHomeomorph_apply, hHomeo.apply_symm_apply]
  rfl

/-- Lift a continuous map `P → OverSections (thinBar Y)` to `OverSections (thinBarSub Y A)`
given that its label image lies in `Set.range (toTop.map A.ι)`. -/
private def liftSectionsToSubbar [LocallyCompactSpace X] (Y : I ⥤ Over X)
    (A : (nerve I).Subcomplex) {P : Type*} [TopologicalSpace P]
    (g : C(P, OverSections (thinBar Y)))
    (hmem : ∀ p x, thinBarLabel Y ((g p).val x) ∈ Set.range (toTop.map A.ι)) :
    C(P, OverSections (thinBarSub Y A)) :=
  let F := (relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom).symm g
  let hHomeo := thinBarSubHomeomorph Y A
  let FA : Family (ContinuousMap.id X) (thinBarSub Y A).hom.hom P :=
    ⟨⟨fun z ↦ hHomeo.symm ⟨F.val z, hmem z.2 z.1⟩,
      hHomeo.symm.continuous.comp (F.val.continuous.subtype_mk _)⟩,
     fun z ↦ by
       change (thinBar Y).hom ((thinBarSubIncl Y A).left (hHomeo.symm ⟨F.val z, hmem z.2 z.1⟩)) = z.1
       rw [← thinBarSubHomeomorph_apply, hHomeo.apply_symm_apply]
       exact F.property z⟩
  relativeEquiv (ContinuousMap.id X) (thinBarSub Y A).hom.hom FA

private theorem liftSectionsToSubbar_comp [LocallyCompactSpace X] (Y : I ⥤ Over X)
    (A : (nerve I).Subcomplex) {P : Type*} [TopologicalSpace P]
    (g : C(P, OverSections (thinBar Y)))
    (hmem : ∀ p x, thinBarLabel Y ((g p).val x) ∈ Set.range (toTop.map A.ι)) :
    (overSectionsMap (thinBarSubIncl Y A)).comp (liftSectionsToSubbar Y A g hmem) = g := by
  ext p x
  change (thinBarSubIncl Y A).left
    ((thinBarSubHomeomorph Y A).symm ⟨(g p).val x, hmem p x⟩) = (g p).val x
  rw [← thinBarSubHomeomorph_apply, (thinBarSubHomeomorph Y A).apply_symm_apply]

/-- Lift a continuous map `P → |D_I(K)|` to `|D_A(K)|` given that its label image lies
in `Set.range (toTop.map A.ι)`. -/
private def liftDiagToSubbar (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex)
    {P : Type*} [TopologicalSpace P] (f : C(P, |diagBar K|))
    (hmem : ∀ p, toTop.map (diagBarLabel K) (f p) ∈ Set.range (toTop.map A.ι)) :
    C(P, |diagBarSub K A|) :=
  ⟨fun p ↦ (diagBarSubHomeomorph K A).symm ⟨f p, hmem p⟩,
    (diagBarSubHomeomorph K A).symm.continuous.comp (f.continuous.subtype_mk _)⟩

private theorem liftDiagToSubbar_comp (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex)
    {P : Type*} [TopologicalSpace P] (f : C(P, |diagBar K|))
    (hmem : ∀ p, toTop.map (diagBarLabel K) (f p) ∈ Set.range (toTop.map A.ι)) :
    (toTop.map (diagBarSubIncl K A)).hom.comp (liftDiagToSubbar K A f hmem) = f := by
  ext p
  change toTop.map (diagBarSubIncl K A) ((diagBarSubHomeomorph K A).symm ⟨f p, hmem p⟩) = f p
  rw [← diagBarSubHomeomorph_apply, (diagBarSubHomeomorph K A).apply_symm_apply]

private theorem overSectionsMap_thinBarSubIncl_injective (Y : I ⥤ Over X)
    (A : (nerve I).Subcomplex) :
    Function.Injective (overSectionsMap (thinBarSubIncl Y A)) := by
  intro s₁ s₂ h
  apply Subtype.ext
  ext x
  exact (isClosedEmbedding_thinBarSubIncl Y A).injective
    (congrArg (fun s : OverSections (thinBar Y) ↦ s.val x) h)

private theorem toTop_diagBarSubIncl_injective (K : I ⥤ SSet.{u}) (A : (nerve I).Subcomplex) :
    Function.Injective (toTop.map (diagBarSubIncl K A)) := by
  intro z₁ z₂ h
  apply (diagBarSubHomeomorph K A).injective
  apply Subtype.ext
  rw [diagBarSubHomeomorph_apply, diagBarSubHomeomorph_apply]
  exact h

private theorem range_toTop_subcomplex_mono {S : SSet.{u}} {A B : S.Subcomplex} (hAB : A ≤ B) :
    Set.range (toTop.map A.ι) ⊆ Set.range (toTop.map B.ι) := by
  rintro _ ⟨z, rfl⟩
  refine ⟨toTop.map (SSet.Subcomplex.homOfLE hAB) z, ?_⟩
  rw [← toTop.map_comp_apply]
  rfl

/-- **Main Theorem (Continuous Adjoint Form — toward HTT Remark 7.3.4.13)**:
For any compact Hausdorff space `X`, any small ordinary filtered category `I`
(retaining parallel arrows), and any strict diagram `Y : I ⥤ Over X`, the continuous
section-space bar comparison
`|D_I(Sing_X(Y_-, X))| → M_X(T_I(Y))`
is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_barComparisonAdjoint
    [CompactSpace X] [T2Space X] [CategoryTheory.IsFiltered I] (Y : I ⥤ Over X) :
    IsWeakHomotopyEquivalence (barComparisonAdjoint Y) := by
  let Φ := barComparisonAdjoint Y
  let K := relativeSectionDiagram Y
  refine ⟨⟨?_, ?_⟩, fun z n ↦ ?_⟩
  · -- (1) Injectivity on π₀
    intro c₀ c₁ hEq
    obtain ⟨z₀, rfl⟩ := ZerothHomotopy.mk_surjective c₀
    obtain ⟨z₁, rfl⟩ := ZerothHomotopy.mk_surjective c₁
    obtain ⟨γ⟩ : Joined (Φ z₀) (Φ z₁) := Quotient.exact hEq
    -- Compact label support of `γ` and `{z₀, z₁}`.
    let Fγ := (relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom).symm γ.toContinuousMap
    obtain ⟨A₁, hA₁, hA₁K⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I)
      (isCompact_range ((thinBarLabel Y).continuous.comp Fγ.val.continuous))
    let pts : Set |nerve I| :=
      {toTop.map (diagBarLabel K) z₀, toTop.map (diagBarLabel K) z₁}
    have hpts : IsCompact pts := (Set.toFinite pts).isCompact
    obtain ⟨A₂, hA₂, hA₂K⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I) hpts
    let A : (nerve I).Subcomplex := A₁ ⊔ A₂
    have hAfin : A.toSSet.Finite := finite_sup_subcomplex
    have hz₀_mem : toTop.map (diagBarLabel K) z₀ ∈ Set.range (toTop.map A.ι) :=
      range_toTop_subcomplex_mono le_sup_right (hA₂K (by simp [pts]))
    have hz₁_mem : toTop.map (diagBarLabel K) z₁ ∈ Set.range (toTop.map A.ι) :=
      range_toTop_subcomplex_mono le_sup_right (hA₂K (by simp [pts]))
    let z₀' : |diagBarSub K A| := (diagBarSubHomeomorph K A).symm ⟨z₀, hz₀_mem⟩
    let z₁' : |diagBarSub K A| := (diagBarSubHomeomorph K A).symm ⟨z₁, hz₁_mem⟩
    have hz₀' : toTop.map (diagBarSubIncl K A) z₀' = z₀ := by
      rw [← diagBarSubHomeomorph_apply, (diagBarSubHomeomorph K A).apply_symm_apply]
    have hz₁' : toTop.map (diagBarSubIncl K A) z₁' = z₁ := by
      rw [← diagBarSubHomeomorph_apply, (diagBarSubHomeomorph K A).apply_symm_apply]
    have hγ_mem : ∀ r x, thinBarLabel Y ((γ r).val x) ∈ Set.range (toTop.map A.ι) := fun r x ↦
      range_toTop_subcomplex_mono le_sup_left (hA₁K ⟨(x, r), rfl⟩)
    let γA_map := liftSectionsToSubbar Y A γ.toContinuousMap hγ_mem
    have hγA0 : γA_map 0 = barComparisonSubAdjoint Y A z₀' := by
      apply overSectionsMap_thinBarSubIncl_injective Y A
      have h1 := congrArg (fun f : C(unitInterval, OverSections (thinBar Y)) ↦ f 0)
        (liftSectionsToSubbar_comp Y A γ.toContinuousMap hγ_mem)
      have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f z₀')
        (barComparisonSubAdjoint_incl Y A)
      exact h1.trans (γ.source.trans ((congrArg Φ hz₀').symm.trans h2.symm))
    have hγA1 : γA_map 1 = barComparisonSubAdjoint Y A z₁' := by
      apply overSectionsMap_thinBarSubIncl_injective Y A
      have h1 := congrArg (fun f : C(unitInterval, OverSections (thinBar Y)) ↦ f 1)
        (liftSectionsToSubbar_comp Y A γ.toContinuousMap hγ_mem)
      have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f z₁')
        (barComparisonSubAdjoint_incl Y A)
      exact h1.trans (γ.target.trans ((congrArg Φ hz₁').symm.trans h2.symm))
    let γA : Path (barComparisonSubAdjoint Y A z₀') (barComparisonSubAdjoint Y A z₁') :=
      ⟨γA_map, hγA0, hγA1⟩
    -- Obtain a right cone on `A` using `exists_rightCone_nerve_of_isFiltered`.
    obtain ⟨q, hq⟩ := exists_rightCone_nerve_of_isFiltered hAfin A.ι
    let j := coneApex q
    let ρD : C(|diagBarSub K A|, |relativeSingularSet (Y.obj j) ⊤|) :=
      (toTop.map (diagBarCollapse q hq K)).hom
    let ιj : C(|relativeSingularSet (Y.obj j) ⊤|, |diagBar K|) :=
      (toTop.map (diagBarStageIncl K j)).hom
    let ρT := overSectionsMap (thinBarCollapse q hq Y)
    have hjoined_j : Joined (stageAdjoint (Y.obj j) (ρD z₀')) (stageAdjoint (Y.obj j) (ρD z₁')) := by
      have hsq0 := congrArg (fun f : C(|diagBarSub K A|, OverSections (Y.obj j)) ↦ f z₀')
        (barComparisonSubAdjoint_collapse q hq Y)
      have hsq1 := congrArg (fun f : C(|diagBarSub K A|, OverSections (Y.obj j)) ↦ f z₁')
        (barComparisonSubAdjoint_collapse q hq Y)
      change Joined (((stageAdjoint (Y.obj j)).comp ρD) z₀') (((stageAdjoint (Y.obj j)).comp ρD) z₁')
      rw [← hsq0, ← hsq1]
      exact ⟨γA.map ρT.continuous⟩
    have hmk_j : ZerothHomotopy.mk (ρD z₀') = ZerothHomotopy.mk (ρD z₁') :=
      (isWeakHomotopyEquivalence_stageAdjoint (Y.obj j)).1.injective (Quotient.sound hjoined_j)
    have hHD := diagBarCollapseHomotopy q hq K
    have h0 : ZerothHomotopy.mk z₀ = ZerothHomotopy.mk (ιj (ρD z₀')) := by
      rw [← hz₀']
      exact ZerothHomotopy.sound (homotopyPointPath hHD z₀')
    have h1 : ZerothHomotopy.mk z₁ = ZerothHomotopy.mk (ιj (ρD z₁')) := by
      rw [← hz₁']
      exact ZerothHomotopy.sound (homotopyPointPath hHD z₁')
    have hmid : ZerothHomotopy.mk (ιj (ρD z₀')) = ZerothHomotopy.mk (ιj (ρD z₁')) :=
      congrArg (zerothHomotopyMap ιj) hmk_j
    exact h0.trans (hmid.trans h1.symm)
  · -- (2) Surjectivity on π₀
    intro c
    obtain ⟨g, rfl⟩ := ZerothHomotopy.mk_surjective c
    let gConst : C(PUnit.{1}, OverSections (thinBar Y)) := ContinuousMap.const PUnit.{1} g
    obtain ⟨A, hAfin, gA, hgA⟩ := exists_finite_subbar_factor_sections Y gConst
    let sA : OverSections (thinBarSub Y A) := gA PUnit.unit
    have hsA : overSectionsMap (thinBarSubIncl Y A) sA = g :=
      congrArg (fun f : C(PUnit.{1}, OverSections (thinBar Y)) ↦ f PUnit.unit) hgA
    obtain ⟨q, hq⟩ := exists_rightCone_nerve_of_isFiltered hAfin A.ι
    let j := coneApex q
    let ιj : C(|relativeSingularSet (Y.obj j) ⊤|, |diagBar K|) :=
      (toTop.map (diagBarStageIncl K j)).hom
    let H_T := thinBarCollapseSectionHomotopy q hq Y
    have hpath1 : ZerothHomotopy.mk g =
        ZerothHomotopy.mk (overSectionsMap (thinBarStageIncl Y j)
          (overSectionsMap (thinBarCollapse q hq Y) sA)) := by
      rw [← hsA]
      exact ZerothHomotopy.sound (homotopyPointPath H_T sA)
    obtain ⟨a, ha⟩ := (isWeakHomotopyEquivalence_stageAdjoint (Y.obj j)).1.surjective
      (ZerothHomotopy.mk (overSectionsMap (thinBarCollapse q hq Y) sA))
    obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective a
    refine ⟨ZerothHomotopy.mk (ιj w), ?_⟩
    rw [zerothHomotopyMap_mk, hpath1]
    have hstage : (Φ.comp ιj) w =
        overSectionsMap (thinBarStageIncl Y j) (stageAdjoint (Y.obj j) w) :=
      congrArg (fun f : C(|relativeSingularSet (Y.obj j) ⊤|, OverSections (thinBar Y)) ↦ f w)
        (barComparisonAdjoint_stage Y j)
    change ZerothHomotopy.mk ((Φ.comp ιj) w) = _
    rw [hstage]
    exact congrArg (zerothHomotopyMap (overSectionsMap (thinBarStageIncl Y j))) ha
  · -- (3) Bijectivity on π_{n+1} at arbitrary `z : |diagBar K|`
    -- First connect `z` by a path to a realized vertex `realizedVertex v`.
    let eComp := realizationComponentEquiv (diagBar K)
    obtain ⟨v, hv⟩ := π₀.mk_surjective (eComp.symm (ZerothHomotopy.mk z))
    have hc : ZerothHomotopy.mk (realizedVertex v) = ZerothHomotopy.mk z := by
      rw [← realizationComponentEquiv_mk]
      change eComp (π₀.mk v) = _
      rw [hv, Equiv.apply_symm_apply]
    obtain ⟨γ0⟩ : Joined (realizedVertex v) z := Quotient.exact hc
    -- Now prove injectivity and surjectivity at the realized vertex `realizedVertex v`.
    let A_v : (nerve I).Subcomplex := Subcomplex.ofSimplex v.1
    have hAv_fin : A_v.toSSet.Finite := inferInstance
    have hv_mem : v.1 ∈ A_v.obj (op ⦋0⦌) := Subcomplex.mem_ofSimplex_obj v.1
    constructor
    · -- (3a) Injectivity of `homotopyGroupMap Φ (realizedVertex v) n`
      rw [← homotopyGroupMap_injective_iff_of_path Φ γ0 n]
      apply (injective_iff_map_eq_one _).mpr
      intro a ha
      obtain ⟨p, rfl⟩ := Quotient.exists_rep a
      rw [homotopyGroupMap_mk, HomotopyGroup.one_def] at ha
      obtain ⟨Hnull⟩ : ContinuousMap.HomotopicRel (postcomposeGenLoop Φ p).val
          (GenLoop.const : GenLoop (Fin (n + 1)) (OverSections (thinBar Y)) (Φ (realizedVertex v))).val
          (Cube.boundary (Fin (n + 1))) := Quotient.exact ha
      -- Find finite subcomplex `A` containing `v.1`, the label image of `p`, and that of `Hnull`.
      obtain ⟨A_p, hAp, hApK⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I)
        (isCompact_range ((toTop.map (diagBarLabel K)).hom.continuous.comp p.val.continuous))
      let FH := (relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom).symm Hnull.toContinuousMap
      obtain ⟨A_H, hAH, hAHK⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I)
        (isCompact_range ((thinBarLabel Y).continuous.comp FH.val.continuous))
      let A : (nerve I).Subcomplex := A_v ⊔ (A_p ⊔ A_H)
      have : (A_p ⊔ A_H).toSSet.Finite := finite_sup_subcomplex
      have hAfin : A.toSSet.Finite := finite_sup_subcomplex
      have hv_A : v.1 ∈ A.obj (op ⦋0⦌) := Set.mem_union_left _ hv_mem
      let vA : (diagBarSub K A) _⦋0⦌ := ⟨⟨v.1, hv_A⟩, v.2⟩
      have hvA_eq : toTop.map (diagBarSubIncl K A) (realizedVertex vA) = realizedVertex v :=
        realizedVertex_naturality (diagBarSubIncl K A) vA
      have hp_mem : ∀ t, toTop.map (diagBarLabel K) (p t) ∈ Set.range (toTop.map A.ι) := fun t ↦
        range_toTop_subcomplex_mono (le_trans le_sup_left le_sup_right) (hApK ⟨t, rfl⟩)
      let pA_map := liftDiagToSubbar K A p.val hp_mem
      have hpA_bdry : ∀ t ∈ Cube.boundary (Fin (n + 1)), pA_map t = realizedVertex vA := by
        intro t ht
        apply toTop_diagBarSubIncl_injective K A
        have h1 := congrArg (fun f : C(Fin (n + 1) → unitInterval, |diagBar K|) ↦ f t)
          (liftDiagToSubbar_comp K A p.val hp_mem)
        exact h1.trans ((p.property t ht).trans hvA_eq.symm)
      let pA : GenLoop (Fin (n + 1)) |diagBarSub K A| (realizedVertex vA) := ⟨pA_map, hpA_bdry⟩
      have hH_mem : ∀ w x, thinBarLabel Y ((Hnull w).val x) ∈ Set.range (toTop.map A.ι) := fun w x ↦
        range_toTop_subcomplex_mono (le_trans le_sup_right le_sup_right) (hAHK ⟨(x, w), rfl⟩)
      let HA_map := liftSectionsToSubbar Y A Hnull.toContinuousMap hH_mem
      have hHA_zero : ∀ t, HA_map (0, t) = barComparisonSubAdjoint Y A (pA t) := by
        intro t
        apply overSectionsMap_thinBarSubIncl_injective Y A
        have h1 := congrArg (fun f : C(_, OverSections (thinBar Y)) ↦ f (0, t))
          (liftSectionsToSubbar_comp Y A Hnull.toContinuousMap hH_mem)
        have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f (pA t))
          (barComparisonSubAdjoint_incl Y A)
        have h3 := congrArg (fun f : C(Fin (n + 1) → unitInterval, |diagBar K|) ↦ f t)
          (liftDiagToSubbar_comp K A p.val hp_mem)
        exact h1.trans ((Hnull.map_zero_left t).trans ((congrArg Φ h3.symm).trans h2.symm))
      have hHA_one : ∀ t, HA_map (1, t) = barComparisonSubAdjoint Y A (realizedVertex vA) := by
        intro t
        apply overSectionsMap_thinBarSubIncl_injective Y A
        have h1 := congrArg (fun f : C(_, OverSections (thinBar Y)) ↦ f (1, t))
          (liftSectionsToSubbar_comp Y A Hnull.toContinuousMap hH_mem)
        have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f (realizedVertex vA))
          (barComparisonSubAdjoint_incl Y A)
        exact h1.trans ((Hnull.map_one_left t).trans ((congrArg Φ hvA_eq.symm).trans h2.symm))
      have hHA_prop : ∀ r t, t ∈ Cube.boundary (Fin (n + 1)) →
          HA_map (r, t) = barComparisonSubAdjoint Y A (pA t) := by
        intro r t ht
        apply overSectionsMap_thinBarSubIncl_injective Y A
        have h1 := congrArg (fun f : C(_, OverSections (thinBar Y)) ↦ f (r, t))
          (liftSectionsToSubbar_comp Y A Hnull.toContinuousMap hH_mem)
        have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f (pA t))
          (barComparisonSubAdjoint_incl Y A)
        have h3 := congrArg (fun f : C(Fin (n + 1) → unitInterval, |diagBar K|) ↦ f t)
          (liftDiagToSubbar_comp K A p.val hp_mem)
        exact h1.trans ((Hnull.prop r t ht).trans ((congrArg Φ h3.symm).trans h2.symm))
      let HA : ContinuousMap.HomotopyRel
          (postcomposeGenLoop (barComparisonSubAdjoint Y A) pA).val
          (GenLoop.const : GenLoop (Fin (n + 1)) (OverSections (thinBarSub Y A))
            (barComparisonSubAdjoint Y A (realizedVertex vA))).val
          (Cube.boundary (Fin (n + 1))) :=
        ⟨⟨HA_map, hHA_zero, hHA_one⟩, hHA_prop⟩
      -- Collapse via a right cone `q` on `A`.
      obtain ⟨q, hq⟩ := exists_rightCone_nerve_of_isFiltered hAfin A.ι
      let j := coneApex q
      let ρD : C(|diagBarSub K A|, |relativeSingularSet (Y.obj j) ⊤|) :=
        (toTop.map (diagBarCollapse q hq K)).hom
      let ιj : C(|relativeSingularSet (Y.obj j) ⊤|, |diagBar K|) :=
        (toTop.map (diagBarStageIncl K j)).hom
      let ρT := overSectionsMap (thinBarCollapse q hq Y)
      let pA_cl : π_ (n + 1) |diagBarSub K A| (realizedVertex vA) := ⟦pA⟧
      have hnull_j : homotopyGroupMap (stageAdjoint (Y.obj j)) (ρD (realizedVertex vA)) n
          (homotopyGroupMap ρD (realizedVertex vA) n pA_cl) = 1 := by
        rw [← MonoidHom.comp_apply, ← homotopyGroupMap_comp]
        have hcomp_one : ∀ {f g : C(|diagBarSub K A|, OverSections (Y.obj j))} (hfg : f = g),
            homotopyGroupMap f (realizedVertex vA) n pA_cl = 1 →
            homotopyGroupMap g (realizedVertex vA) n pA_cl = 1 := by
          rintro f _ rfl h; exact h
        refine hcomp_one (barComparisonSubAdjoint_collapse q hq Y) ?_
        rw [homotopyGroupMap_comp, MonoidHom.comp_apply]
        change homotopyGroupMap ρT _ n (homotopyGroupMap (barComparisonSubAdjoint Y A)
          (realizedVertex vA) n ⟦pA⟧) = 1
        rw [homotopyGroupMap_mk]
        have hA_one : (⟦postcomposeGenLoop (barComparisonSubAdjoint Y A) pA⟧ :
            π_ (n + 1) (OverSections (thinBarSub Y A))
              (barComparisonSubAdjoint Y A (realizedVertex vA))) =
            (1 : π_ (n + 1) (OverSections (thinBarSub Y A))
              (barComparisonSubAdjoint Y A (realizedVertex vA))) := by
          rw [HomotopyGroup.one_def]
          exact Quotient.sound ⟨HA⟩
        rw [hA_one, map_one]
      have hpj_one : homotopyGroupMap ρD (realizedVertex vA) n pA_cl = 1 :=
        (injective_iff_map_eq_one _).mp
          ((isWeakHomotopyEquivalence_stageAdjoint (Y.obj j)).2 _ n).injective _ hnull_j
      have hpj_push : homotopyGroupMap (ιj.comp ρD) (realizedVertex vA) n pA_cl = 1 := by
        rw [homotopyGroupMap_comp, MonoidHom.comp_apply, hpj_one, map_one]
      let H_D := diagBarCollapseHomotopy q hq K
      have hhtp := congrFun (homotopyGroupMap_homotopy H_D (realizedVertex vA) n) pA_cl
      have hhtp1 := congrFun (homotopyGroupMap_homotopy H_D (realizedVertex vA) n) 1
      simp only [Function.comp_apply, map_one] at hhtp hhtp1
      have hEq1 : homotopyGroupEquivOfPath (homotopyPointPath H_D (realizedVertex vA))
          (homotopyGroupMap (toTop.map (diagBarSubIncl K A)).hom (realizedVertex vA) n pA_cl) =
          homotopyGroupEquivOfPath (homotopyPointPath H_D (realizedVertex vA)) 1 :=
        hhtp.symm.trans (hpj_push.trans hhtp1)
      have hIncl_one : homotopyGroupMap (toTop.map (diagBarSubIncl K A)).hom
          (realizedVertex vA) n pA_cl = 1 :=
        (homotopyGroupEquivOfPath (homotopyPointPath H_D (realizedVertex vA))).injective hEq1
      -- Identify `postcomposeGenLoop (toTop.map (diagBarSubIncl K A)).hom pA` with `p` along `hvA_eq`.
      have hcast : ∀ {z₁ z₂ : |diagBar K|} (ez : z₁ = z₂)
          (q₁ : GenLoop (Fin (n + 1)) |diagBar K| z₁) (q₂ : GenLoop (Fin (n + 1)) |diagBar K| z₂),
          (∀ t, q₁ t = q₂ t) →
          (⟦q₁⟧ : π_ (n + 1) |diagBar K| z₁) = (1 : π_ (n + 1) |diagBar K| z₁) →
          (⟦q₂⟧ : π_ (n + 1) |diagBar K| z₂) = (1 : π_ (n + 1) |diagBar K| z₂) := by
        rintro z₁ _ rfl q₁ q₂ hq h1
        have : q₁ = q₂ := GenLoop.ext _ _ hq
        rwa [← this]
      exact hcast hvA_eq (postcomposeGenLoop (toTop.map (diagBarSubIncl K A)).hom pA) p
        (fun t ↦ congrArg (fun f : C(Fin (n + 1) → unitInterval, |diagBar K|) ↦ f t)
          (liftDiagToSubbar_comp K A p.val hp_mem)) hIncl_one
    · -- (3b) Surjectivity of `homotopyGroupMap Φ (realizedVertex v) n`
      rw [← homotopyGroupMap_surjective_iff_of_path Φ γ0 n]
      intro b
      obtain ⟨p, rfl⟩ := Quotient.exists_rep b
      let Fp := (relativeEquiv (ContinuousMap.id X) (thinBar Y).hom.hom).symm p.val
      obtain ⟨A_p, hAp, hApK⟩ := exists_finite_subcomplex_of_isCompact_realization (nerve I)
        (isCompact_range ((thinBarLabel Y).continuous.comp Fp.val.continuous))
      let A : (nerve I).Subcomplex := A_v ⊔ A_p
      have hAfin : A.toSSet.Finite := finite_sup_subcomplex
      have hv_A : v.1 ∈ A.obj (op ⦋0⦌) := Set.mem_union_left _ hv_mem
      let vA : (diagBarSub K A) _⦋0⦌ := ⟨⟨v.1, hv_A⟩, v.2⟩
      have hvA_eq : toTop.map (diagBarSubIncl K A) (realizedVertex vA) = realizedVertex v :=
        realizedVertex_naturality (diagBarSubIncl K A) vA
      have hp_mem : ∀ t x, thinBarLabel Y ((p t).val x) ∈ Set.range (toTop.map A.ι) := fun t x ↦
        range_toTop_subcomplex_mono le_sup_right (hApK ⟨(x, t), rfl⟩)
      let pA_map := liftSectionsToSubbar Y A p.val hp_mem
      have hpA_bdry : ∀ t ∈ Cube.boundary (Fin (n + 1)),
          pA_map t = barComparisonSubAdjoint Y A (realizedVertex vA) := by
        intro t ht
        apply overSectionsMap_thinBarSubIncl_injective Y A
        have h1 := congrArg (fun f : C(Fin (n + 1) → unitInterval, OverSections (thinBar Y)) ↦ f t)
          (liftSectionsToSubbar_comp Y A p.val hp_mem)
        have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f (realizedVertex vA))
          (barComparisonSubAdjoint_incl Y A)
        exact h1.trans ((p.property t ht).trans ((congrArg Φ hvA_eq.symm).trans h2.symm))
      let pA : GenLoop (Fin (n + 1)) (OverSections (thinBarSub Y A))
          (barComparisonSubAdjoint Y A (realizedVertex vA)) := ⟨pA_map, hpA_bdry⟩
      -- Collapse via a right cone `q` on `A`.
      obtain ⟨q, hq⟩ := exists_rightCone_nerve_of_isFiltered hAfin A.ι
      let j := coneApex q
      let ρD : C(|diagBarSub K A|, |relativeSingularSet (Y.obj j) ⊤|) :=
        (toTop.map (diagBarCollapse q hq K)).hom
      let ιj : C(|relativeSingularSet (Y.obj j) ⊤|, |diagBar K|) :=
        (toTop.map (diagBarStageIncl K j)).hom
      let ρT := overSectionsMap (thinBarCollapse q hq Y)
      have hsq_v : ρT (barComparisonSubAdjoint Y A (realizedVertex vA)) =
          stageAdjoint (Y.obj j) (ρD (realizedVertex vA)) :=
        congrArg (fun f : C(|diagBarSub K A|, OverSections (Y.obj j)) ↦ f (realizedVertex vA))
          (barComparisonSubAdjoint_collapse q hq Y)
      let p_j : GenLoop (Fin (n + 1)) (OverSections (Y.obj j))
          (stageAdjoint (Y.obj j) (ρD (realizedVertex vA))) :=
        ⟨(postcomposeGenLoop ρT pA).val, fun t ht ↦
          ((postcomposeGenLoop ρT pA).property t ht).trans hsq_v⟩
      obtain ⟨a_j, ha_j⟩ := ((isWeakHomotopyEquivalence_stageAdjoint (Y.obj j)).2
        (ρD (realizedVertex vA)) n).surjective ⟦p_j⟧
      -- Push `a_j` into `|diagBar K|` and pull back along `γD`.
      let H_D := diagBarCollapseHomotopy q hq K
      let H_T := thinBarCollapseSectionHomotopy q hq Y
      let γD : Path (realizedVertex v) (ιj (ρD (realizedVertex vA))) :=
        (homotopyPointPath H_D (realizedVertex vA)).cast hvA_eq.symm rfl
      let a : π_ (n + 1) |diagBar K| (realizedVertex v) :=
        (homotopyGroupEquivOfPath γD).symm
          (homotopyGroupMap ιj (ρD (realizedVertex vA)) n a_j)
      refine ⟨a, ?_⟩
      -- Compare images after applying `homotopyGroupEquivOfPath (γD.map Φ.continuous)`.
      apply (homotopyGroupEquivOfPath (γD.map Φ.continuous)).injective
      rw [← homotopyGroupMap_equivOfPath Φ γD n a]
      dsimp only [a]
      rw [Equiv.apply_symm_apply, ← MonoidHom.comp_apply, ← homotopyGroupMap_comp]
      have hstage_eq : Φ.comp ιj =
          (overSectionsMap (thinBarStageIncl Y j)).comp (stageAdjoint (Y.obj j)) :=
        barComparisonAdjoint_stage Y j
      -- Identify `γD.map Φ.continuous` with `homotopyPointPath H_T` along basepoint equalities.
      have hpath_eq : ∀ r : unitInterval,
          (γD.map Φ.continuous) r = homotopyPointPath H_T (barComparisonSubAdjoint Y A (realizedVertex vA)) r :=
        fun r ↦ basepointPath_agreement q hq Y vA r
      have hhtpT : homotopyGroupMap ((overSectionsMap (thinBarStageIncl Y j)).comp ρT)
            (barComparisonSubAdjoint Y A (realizedVertex vA)) n
              (⟦pA⟧ : π_ (n + 1) (OverSections (thinBarSub Y A))
                (barComparisonSubAdjoint Y A (realizedVertex vA))) =
          homotopyGroupEquivOfPath
            (homotopyPointPath H_T (barComparisonSubAdjoint Y A (realizedVertex vA)))
            (⟦postcomposeGenLoop (overSectionsMap (thinBarSubIncl Y A)) pA⟧ :
              π_ (n + 1) (OverSections (thinBar Y))
                (overSectionsMap (thinBarSubIncl Y A)
                  (barComparisonSubAdjoint Y A (realizedVertex vA)))) := by
        have h := congrFun
          (homotopyGroupMap_homotopy H_T (barComparisonSubAdjoint Y A (realizedVertex vA)) n)
          (⟦pA⟧ : π_ (n + 1) (OverSections (thinBarSub Y A))
            (barComparisonSubAdjoint Y A (realizedVertex vA)))
        change _ = homotopyGroupEquivOfPath _
          (homotopyGroupMap (overSectionsMap (thinBarSubIncl Y A))
            (barComparisonSubAdjoint Y A (realizedVertex vA)) n ⟦pA⟧) at h
        rw [homotopyGroupMap_mk] at h
        exact h
      -- Transport the equality along the basepoint identifications `hvA_eq`, `hstage_eq`, and `hsq_v`.
      have htransport :
          ∀ {y₀ y₁ y₀' y₁' : OverSections (thinBar Y)}
            (e₀ : y₀ = y₀') (e₁ : y₁ = y₁')
            (δ : Path y₀ y₁) (δ' : Path y₀' y₁') (hδ : ∀ r, δ r = δ' r)
            (u : GenLoop (Fin (n + 1)) (OverSections (thinBar Y)) y₀)
            (u' : GenLoop (Fin (n + 1)) (OverSections (thinBar Y)) y₀') (hu : ∀ t, u t = u' t)
            (c : π_ (n + 1) (OverSections (thinBar Y)) y₁)
            (c' : π_ (n + 1) (OverSections (thinBar Y)) y₁') (hc : HEq c c'),
            c' = homotopyGroupEquivOfPath δ' ⟦u'⟧ →
            c = homotopyGroupEquivOfPath δ ⟦u⟧ := by
        rintro y₀ y₁ _ _ rfl rfl δ δ' hδ u u' hu c c' hc hEq
        cases eq_of_heq hc
        have hδ' : δ = δ' := Path.ext (funext hδ)
        have hu' : u = u' := GenLoop.ext _ _ hu
        rw [hδ', hu']
        exact hEq
      have he₀ : Φ (realizedVertex v) =
          overSectionsMap (thinBarSubIncl Y A) (barComparisonSubAdjoint Y A (realizedVertex vA)) := by
        have h2 := congrArg (fun f : C(|diagBarSub K A|, OverSections (thinBar Y)) ↦ f (realizedVertex vA))
          (barComparisonSubAdjoint_incl Y A)
        exact (congrArg Φ hvA_eq.symm).trans h2.symm
      have he₁ : (Φ.comp ιj) (ρD (realizedVertex vA)) =
          overSectionsMap (thinBarStageIncl Y j) (ρT (barComparisonSubAdjoint Y A (realizedVertex vA))) := by
        have h1 := congrArg (fun f : C(|relativeSingularSet (Y.obj j) ⊤|, OverSections (thinBar Y)) ↦
            f (ρD (realizedVertex vA))) hstage_eq
        exact h1.trans (congrArg (overSectionsMap (thinBarStageIncl Y j)) hsq_v.symm)
      have hheq1 : HEq (homotopyGroupMap (Φ.comp ιj) (ρD (realizedVertex vA)) n a_j)
          (homotopyGroupMap ((overSectionsMap (thinBarStageIncl Y j)).comp (stageAdjoint (Y.obj j)))
            (ρD (realizedVertex vA)) n a_j) := by
        have hfun : ∀ {f g : C(|relativeSingularSet (Y.obj j) ⊤|, OverSections (thinBar Y))}
            (hfg : f = g),
            HEq (homotopyGroupMap f (ρD (realizedVertex vA)) n a_j)
              (homotopyGroupMap g (ρD (realizedVertex vA)) n a_j) := by
          rintro f _ rfl; exact HEq.rfl
        exact hfun hstage_eq
      have heq2 : homotopyGroupMap ((overSectionsMap (thinBarStageIncl Y j)).comp (stageAdjoint (Y.obj j)))
          (ρD (realizedVertex vA)) n a_j =
          (⟦postcomposeGenLoop (overSectionsMap (thinBarStageIncl Y j)) p_j⟧ :
            π_ (n + 1) (OverSections (thinBar Y))
              (overSectionsMap (thinBarStageIncl Y j) (stageAdjoint (Y.obj j) (ρD (realizedVertex vA))))) := by
        rw [homotopyGroupMap_comp, MonoidHom.comp_apply, ha_j, homotopyGroupMap_mk]
      have hheq3 : HEq
          (⟦postcomposeGenLoop (overSectionsMap (thinBarStageIncl Y j)) p_j⟧ :
            π_ (n + 1) (OverSections (thinBar Y))
              (overSectionsMap (thinBarStageIncl Y j) (stageAdjoint (Y.obj j) (ρD (realizedVertex vA)))))
          (homotopyGroupMap ((overSectionsMap (thinBarStageIncl Y j)).comp ρT)
            (barComparisonSubAdjoint Y A (realizedVertex vA)) n ⟦pA⟧) := by
        rw [homotopyGroupMap_mk]
        have hfun : ∀ {y y' : OverSections (Y.obj j)} (hy : y = y')
            (w : GenLoop (Fin (n + 1)) (OverSections (Y.obj j)) y)
            (w' : GenLoop (Fin (n + 1)) (OverSections (Y.obj j)) y')
            (hw : ∀ t, w t = w' t),
            HEq (⟦postcomposeGenLoop (overSectionsMap (thinBarStageIncl Y j)) w⟧ :
                π_ (n + 1) (OverSections (thinBar Y)) (overSectionsMap (thinBarStageIncl Y j) y))
              (⟦postcomposeGenLoop (overSectionsMap (thinBarStageIncl Y j)) w'⟧ :
                π_ (n + 1) (OverSections (thinBar Y)) (overSectionsMap (thinBarStageIncl Y j) y')) := by
          rintro y _ rfl w w' hw
          have : w = w' := GenLoop.ext _ _ hw
          subst this
          exact HEq.rfl
        exact hfun hsq_v.symm p_j (postcomposeGenLoop ρT pA) (fun _ ↦ rfl)
      exact htransport he₀ he₁ (γD.map Φ.continuous)
        (homotopyPointPath H_T (barComparisonSubAdjoint Y A (realizedVertex vA))) hpath_eq
        p (postcomposeGenLoop (overSectionsMap (thinBarSubIncl Y A)) pA)
        (fun t ↦ (congrArg (fun f : C(Fin (n + 1) → unitInterval, OverSections (thinBar Y)) ↦ f t)
          (liftSectionsToSubbar_comp Y A p.val hp_mem)).symm)
        (homotopyGroupMap (Φ.comp ιj) (ρD (realizedVertex vA)) n a_j)
        (homotopyGroupMap ((overSectionsMap (thinBarStageIncl Y j)).comp ρT)
          (barComparisonSubAdjoint Y A (realizedVertex vA)) n ⟦pA⟧)
        (hheq1.trans ((heq_of_eq heq2).trans hheq3))
        hhtpT

/-- **Main Theorem (Simplicial / Kan–Quillen Weak Equivalence Form — toward HTT Remark 7.3.4.13)**:
For any compact Hausdorff space `X`, any small ordinary filtered category `I`
(retaining parallel arrows), and any strict diagram `Y : I ⥤ Over X`, the explicit
bar comparison
`barComparison Y : diagBar (relativeSectionDiagram Y) ⟶ relativeSingularSet (thinBar Y) ⊤`
is a geometric (Kan–Quillen) weak equivalence of simplicial sets. -/
theorem simplicialGeometricWeakEquivalences_barComparison
    [CompactSpace X] [T2Space X] [CategoryTheory.IsFiltered I] (Y : I ⥤ Over X) :
    simplicialGeometricWeakEquivalences (barComparison Y) :=
  (simplicialGeometricWeakEquivalences_barComparison_iff Y).mpr
    (isWeakHomotopyEquivalence_barComparisonAdjoint Y)

end FilteredBarComparison

end
end CompactRelativeBarSections
end HigherToposTheory
