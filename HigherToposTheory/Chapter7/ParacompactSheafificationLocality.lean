module

public import HigherToposTheory.Chapter7.RelativeSingularSheafification
public import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping

import all HigherToposTheory.Chapter7.RelativeSingularSheafification
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Data.Nat.Pairing

/-!
# Arbitrary-space HTT Lemma 7.1.4.2 on the open `F_σ` site

This module completes the full printed statement of
[HTT Lemma 7.1.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=718)
(April 9, 2017 IAS edition, printed p. 700 / PDF p. 718) for **arbitrary topological spaces `X`**
with **no Hausdorff, paracompactness, or topological-basis assumptions**, on the literal open
`F_σ` site `paracompactOpens X`.

The mathematical proof and implementation architecture follow the source-level completion by
`Yonoha` in
`https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3528#issuecomment-8023116271`:
1. Equip finitely supported probability weights `StdSimplex ℝ V` with an auxiliary `ℓ¹` metric
   `WeightL1 V` (`d₁(p, q) = ∑_v |p_v - q_v| ≤ 2`) and prove metric continuity of
   `z ↦ WeightL1.mk (relWeights ι z)` cell by cell on the actual quotient topology of
   `RelativeRealization.Space F`.
2. For each boundary lifting problem `g : Δ[n] ⟶ Sing_X(|F|_X)(U)` over a nonempty open `F_σ`
   set `U ∈ paracompactOpens X`, define `h : U → M := BoundedContinuousFunction Δⁿ (WeightL1 V)`
   by `h(x)(z) = ω(g(x, z))` and prove `Continuous h` using only compactness of `Δⁿ`.
3. Cover the metric (hence paracompact Hausdorff) space `M` by open balls `O_a = B_M(a, ε_a)`
   carrying compact-simplex templates `(V_a, ψ_a)` whose closed supports keep `b(z)_v > 0`
   uniformly for `b ∈ O_a`, choose a locally finite partition of unity `ρM` on `M` subordinate to
   `(O_a)`, and pull back both the cover (`U_a := h⁻¹(O_a) ∈ paracompactOpens X`) and the
   partition (`χ_a := ρM_a ∘ h`) to `U`.
4. Discharge the relative-singular comparison `r₂` for this problem-dependent cover using the
   mounted `RealizedCoveringNerve.contractionOfPartition` and
   `relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse`, without ever assuming
   global sheafness of `Sing_X(|F|_X)` (HTT Proposition 7.1.3.14) or paracompactness of `X`.
5. Reuse the finite-target realization, straight-line homotopy, cellular reduction, and Ken
   Brown's lemma machinery of `HigherToposTheory.Chapter7.RelativeSingularSheafification` to
   obtain `WeakEquivalence ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app F)`
   for every topological space `X : TopCat.{u}`.

## Main results

- `isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ`: **HTT Lemma 7.1.4.2**
  for an arbitrary topological space `X : TopCat.{u}` on `paracompactOpens X`.
- `relativeSheafUnitWeakEquivalence_of_topCat`: supplies `RelativeSheafUnitWeakEquivalence X`
  for every `X : TopCat.{u}` without `[T2Space X]` or `[ParacompactSpace X]`.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
  TopologicalSpace Topology
open HigherToposTheory HigherToposTheory.RelativeSingularSheafification
  HigherToposTheory.SpacesOverBaseModel
open scoped Simplicial SSet.modelCategoryQuillen CategoryTheory.Prod

universe u

namespace HigherToposTheory.ParacompactSheafificationLocality

noncomputable section

/-! ### Section 1: Auxiliary `ℓ¹` metric on finitely supported probability weights -/

section WeightL1Metric

/-- Wrapper around `StdSimplex ℝ V` carrying the auxiliary `ℓ¹` metric
`d₁(p, q) = ∑_v |p_v - q_v| ≤ 2`. Used solely to build a paracompact Hausdorff parameter space
`M = C(Δⁿ, WeightL1 V)` for problem-dependent open `F_σ` covers; never changes the topology of
the relative realization `|F|_X`. -/
private structure WeightL1 (V : Type u) where
  toSimplex : StdSimplex ℝ V

private theorem WeightL1.ext {V : Type u} {p q : WeightL1 V}
    (h : p.toSimplex = q.toSimplex) : p = q := by
  cases p; cases q; congr

private def weightL1Dist {V : Type u} [DecidableEq V] (p q : WeightL1 V) : ℝ :=
  ∑ v ∈ p.toSimplex.weights.support ∪ q.toSimplex.weights.support,
    |p.toSimplex.weights v - q.toSimplex.weights v|

private theorem weightL1Dist_eq_sum_of_subset {V : Type u} [DecidableEq V]
    (p q : WeightL1 V) {S : Finset V}
    (hS : p.toSimplex.weights.support ∪ q.toSimplex.weights.support ⊆ S) :
    weightL1Dist p q = ∑ v ∈ S, |p.toSimplex.weights v - q.toSimplex.weights v| := by
  unfold weightL1Dist
  apply Finset.sum_subset hS
  intro v _ hv
  have hp : p.toSimplex.weights v = 0 :=
    Finsupp.notMem_support_iff.1 (fun h ↦ hv (Finset.mem_union_left _ h))
  have hq : q.toSimplex.weights v = 0 :=
    Finsupp.notMem_support_iff.1 (fun h ↦ hv (Finset.mem_union_right _ h))
  simp [hp, hq]

@[instance_reducible]
private def weightL1MetricSpace (V : Type u) [DecidableEq V] : MetricSpace (WeightL1 V) where
  dist := weightL1Dist
  dist_self p := by simp [weightL1Dist]
  dist_comm p q := by
    unfold weightL1Dist
    rw [Finset.union_comm]
    exact Finset.sum_congr rfl fun v _ ↦ abs_sub_comm _ _
  dist_triangle p q r := by
    let S := p.toSimplex.weights.support ∪ q.toSimplex.weights.support ∪ r.toSimplex.weights.support
    rw [weightL1Dist_eq_sum_of_subset p r (Finset.union_subset
          (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right),
        weightL1Dist_eq_sum_of_subset p q Finset.subset_union_left,
        weightL1Dist_eq_sum_of_subset q r (Finset.union_subset
          (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right),
        ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ ↦ abs_sub_le _ _ _
  eq_of_dist_eq_zero {p q} h := by
    apply WeightL1.ext
    apply StdSimplex.weights_inj.1
    ext v
    by_cases hv : v ∈ p.toSimplex.weights.support ∪ q.toSimplex.weights.support
    · have h0 : |p.toSimplex.weights v - q.toSimplex.weights v| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).1 h v hv
      exact sub_eq_zero.1 (abs_eq_zero.1 h0)
    · have hp : p.toSimplex.weights v = 0 :=
        Finsupp.notMem_support_iff.1 (fun h' ↦ hv (Finset.mem_union_left _ h'))
      have hq : q.toSimplex.weights v = 0 :=
        Finsupp.notMem_support_iff.1 (fun h' ↦ hv (Finset.mem_union_right _ h'))
      rw [hp, hq]

private theorem abs_sub_le_weightL1Dist {V : Type u} [DecidableEq V]
    (p q : WeightL1 V) (v : V) :
    |p.toSimplex.weights v - q.toSimplex.weights v| ≤ weightL1Dist p q := by
  by_cases hv : v ∈ p.toSimplex.weights.support ∪ q.toSimplex.weights.support
  · exact Finset.single_le_sum
      (f := fun w ↦ |p.toSimplex.weights w - q.toSimplex.weights w|)
      (fun _ _ ↦ abs_nonneg _) hv
  · have hp : p.toSimplex.weights v = 0 :=
      Finsupp.notMem_support_iff.1 (fun h' ↦ hv (Finset.mem_union_left _ h'))
    have hq : q.toSimplex.weights v = 0 :=
      Finsupp.notMem_support_iff.1 (fun h' ↦ hv (Finset.mem_union_right _ h'))
    rw [hp, hq, sub_self, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private theorem continuous_weightL1_coord {V : Type u} [DecidableEq V] (v : V) :
    letI := weightL1MetricSpace V
    Continuous (fun p : WeightL1 V ↦ p.toSimplex.weights v) := by
  let := weightL1MetricSpace V
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε, hε, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  change weightL1Dist q p < ε at hq
  exact lt_of_le_of_lt (abs_sub_le_weightL1Dist q p v) hq

private theorem continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The canonical weight map `z ↦ WeightL1.mk (relWeights ι z)` is continuous from the actual
quotient topology on `RelativeRealization.Space F` into the `ℓ¹` metric space `WeightL1 V`. -/
private theorem continuous_weightL1_relWeights
    {X : TopCat.{u}} {B : Set (Opens X)} {V : Type u} [LinearOrder V] [DecidableEq V]
    {F : Bᵒᵖ ⥤ SSet.{u}} (ι : F ⟶ (Functor.const Bᵒᵖ).obj (orderedSimplex V)) :
    letI := weightL1MetricSpace V
    Continuous (fun z : RelativeRealization.Space F ↦ WeightL1.mk (relWeights ι z)) := by
  let := weightL1MetricSpace V
  rw [isQuotientMap_quot_mk.continuous_iff]
  apply continuous_sigma
  rintro ⟨W, m, a⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let S : Finset V := Finset.univ.image (cellVertices ι a)
  have hSupp : ∀ t : StdSimplex ℝ (Fin (m.len + 1)),
      (t.map (cellVertices ι a)).weights.support ⊆ S := by
    intro t v hv
    obtain ⟨j, hj⟩ := relWeights_support_subset_range ι a t v (Finsupp.mem_support_iff.1 hv)
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ j, hj⟩
  have hDistCont : Continuous (fun q : W.1 × StdSimplex ℝ (Fin (m.len + 1)) ↦
      ∑ v ∈ S, |(q.2.map (cellVertices ι a)).weights v - (t₀.map (cellVertices ι a)).weights v|) := by
    apply continuous_finset_sum'
    intro v _
    have hCoord : Continuous (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦
        (t.map (cellVertices ι a)).weights v) := by
      have hEq : (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦ (t.map (cellVertices ι a)).weights v) =
          fun t ↦ ∑ j : Fin (m.len + 1), if cellVertices ι a j = v then t.weights j else 0 := by
        funext t
        rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
          Finsupp.sum_fintype _ _ (by intro _; simp)]
      rw [hEq]
      apply continuous_finset_sum'
      intro j _
      by_cases hj : cellVertices ι a j = v
      · simp only [hj, ↓reduceIte]
        exact StdSimplex.continuous_weights_apply ℝ j
      · simp only [hj, ↓reduceIte]
        exact continuous_const
    exact ((hCoord.comp continuous_snd).sub continuous_const).abs
  have hAt0 : (∑ v ∈ S, |(t₀.map (cellVertices ι a)).weights v -
      (t₀.map (cellVertices ι a)).weights v|) = 0 := by simp
  have hPreOpen : IsOpen ((fun q : W.1 × StdSimplex ℝ (Fin (m.len + 1)) ↦
      ∑ v ∈ S, |(q.2.map (cellVertices ι a)).weights v -
        (t₀.map (cellVertices ι a)).weights v|) ⁻¹' Set.Iio ε) :=
    isOpen_Iio.preimage hDistCont
  have hMem : (x₀, t₀) ∈ (fun q : W.1 × StdSimplex ℝ (Fin (m.len + 1)) ↦
      ∑ v ∈ S, |(q.2.map (cellVertices ι a)).weights v -
        (t₀.map (cellVertices ι a)).weights v|) ⁻¹' Set.Iio ε := by
    show (∑ v ∈ S, |(t₀.map (cellVertices ι a)).weights v -
      (t₀.map (cellVertices ι a)).weights v|) < ε
    rw [hAt0]; exact hε
  refine Filter.mem_of_superset (hPreOpen.mem_nhds hMem) fun q hq ↦ ?_
  show weightL1Dist (WeightL1.mk (q.2.map (cellVertices ι a)))
      (WeightL1.mk (t₀.map (cellVertices ι a))) < ε
  have hSub : (WeightL1.mk (q.2.map (cellVertices ι a))).toSimplex.weights.support ∪
      (WeightL1.mk (t₀.map (cellVertices ι a))).toSimplex.weights.support ⊆ S :=
    Finset.union_subset (hSupp q.2) (hSupp t₀)
  rw [weightL1Dist_eq_sum_of_subset (WeightL1.mk (q.2.map (cellVertices ι a)))
      (WeightL1.mk (t₀.map (cellVertices ι a))) hSub]
  exact hq

end WeightL1Metric

/-! ### Section 2: Open `F_σ` preimages of open metric balls & partition pullbacks -/

section OpenFSigmaPullback

/-- Preimage of an open metric ball under a continuous map from an open `F_σ` subspace `U` of an
arbitrary topological space `X` is again an open `F_σ` subset of `X`. -/
private theorem mem_paracompactOpenBasis_of_preimage_ball
    {X : Type u} [TopologicalSpace X] {U : Opens X} (hU : (U : Set X) ∈ paracompactOpenBasis X)
    {M : Type u} [MetricSpace M] {h : U → M} (hh : Continuous h) (a : M) {ε : ℝ} (hε : 0 < ε) :
    Subtype.val '' (h ⁻¹' Metric.ball a ε) ∈ paracompactOpenBasis X := by
  have hOpen : IsOpen (Subtype.val '' (h ⁻¹' Metric.ball a ε)) :=
    U.isOpen.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage hh)
  obtain ⟨_, K, hKclosed, hKunion⟩ := hU
  have hClosedPre : ∀ k : ℕ, ∃ D : Set X, IsClosed D ∧
      Subtype.val ⁻¹' D = h ⁻¹' Metric.closedBall a (ε - ε / ((k : ℝ) + 2)) := fun k ↦
    isClosed_induced_iff.1 (Metric.isClosed_closedBall.preimage hh)
  choose D hDclosed hDeq using hClosedPre
  refine ⟨hOpen, fun n ↦ K (Nat.unpair n).1 ∩ D (Nat.unpair n).2,
    fun n ↦ (hKclosed _).inter (hDclosed _), ?_⟩
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Metric.mem_ball, Set.mem_iUnion, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨x', hx'⟩, hlt, rfl⟩
    have hxK : ∃ j, x' ∈ K j := by
      have : x' ∈ ⋃ j, K j := hKunion ▸ hx'
      exact Set.mem_iUnion.1 this
    obtain ⟨j, hj⟩ := hxK
    have hpos : 0 < ε - dist (h ⟨x', hx'⟩) a := sub_pos.2 hlt
    obtain ⟨k, hk⟩ := exists_nat_gt (ε / (ε - dist (h ⟨x', hx'⟩) a))
    have hle : dist (h ⟨x', hx'⟩) a ≤ ε - ε / ((k : ℝ) + 2) := by
      have hk2 : 0 < (k : ℝ) + 2 := by positivity
      have hdiv : ε / ((k : ℝ) + 2) < ε - dist (h ⟨x', hx'⟩) a := by
        rw [div_lt_iff₀ hk2]
        have h1 : ε < (k : ℝ) * (ε - dist (h ⟨x', hx'⟩) a) := (div_lt_iff₀ hpos).1 hk
        nlinarith
      linarith
    have hxD : x' ∈ D k := by
      have : (⟨x', hx'⟩ : U) ∈ h ⁻¹' Metric.closedBall a (ε - ε / ((k : ℝ) + 2)) := hle
      rwa [← hDeq k] at this
    exact ⟨Nat.pair j k, by simpa [Nat.unpair_pair] using ⟨hj, hxD⟩⟩
  · rintro ⟨n, hxK, hxD⟩
    have hxU : x ∈ (U : Set X) := hKunion.symm ▸ Set.mem_iUnion.2 ⟨(Nat.unpair n).1, hxK⟩
    refine ⟨⟨x, hxU⟩, ?_, rfl⟩
    have hcb : (⟨x, hxU⟩ : U) ∈ h ⁻¹' Metric.closedBall a (ε - ε / (((Nat.unpair n).2 : ℝ) + 2)) := by
      rw [← hDeq (Nat.unpair n).2]
      exact hxD
    have hle : dist (h ⟨x, hxU⟩) a ≤ ε - ε / (((Nat.unpair n).2 : ℝ) + 2) := hcb
    have hdivpos : 0 < ε / (((Nat.unpair n).2 : ℝ) + 2) := by positivity
    linarith

/-- Pullback of a locally finite partition of unity along a continuous map `h : Y → M`. -/
private def pullbackPartitionOfUnity {Y M : Type u} [TopologicalSpace Y] [TopologicalSpace M]
    {J : Type u} (ρ : PartitionOfUnity J M) (h : C(Y, M)) : PartitionOfUnity J Y where
  toFun j := (ρ j).comp h
  locallyFinite' := by
    intro y
    obtain ⟨N, hN, hFin⟩ := ρ.locallyFinite (h y)
    refine ⟨h ⁻¹' N, h.continuous.continuousAt.preimage_mem_nhds hN, hFin.subset ?_⟩
    intro j hj
    rcases hj with ⟨y', hy'N, hy'supp⟩
    exact ⟨h y', hy'N, hy'supp⟩
  nonneg' j y := ρ.nonneg j (h y)
  sum_eq_one' y _ := ρ.sum_eq_one (Set.mem_univ (h y))
  sum_le_one' y := ρ.sum_le_one (h y)

private theorem tsupport_pullbackPartitionOfUnity_subset
    {Y M : Type u} [TopologicalSpace Y] [TopologicalSpace M]
    {J : Type u} (ρ : PartitionOfUnity J M) (h : C(Y, M)) (j : J) :
    tsupport (pullbackPartitionOfUnity ρ h j) ⊆ h ⁻¹' tsupport (ρ j) := by
  have hSub : Function.support (pullbackPartitionOfUnity ρ h j) ⊆ h ⁻¹' tsupport (ρ j) := fun y hy ↦
    subset_closure hy
  exact closure_minimal hSub ((isClosed_tsupport _).preimage h.continuous)

end OpenFSigmaPullback

/-! ### Section 3: Arbitrary-space cellular local-cylinder lifting -/

section ArbitrarySpaceCellular

private theorem paracompactOpens_inf_mem (X : TopCat.{u})
    (W₁ W₂ : paracompactOpens X) : W₁.1 ⊓ W₂.1 ∈ paracompactOpens X :=
  inter_mem_paracompactOpenBasis W₁.2 W₂.2

/-- **Arbitrary-space cellular local-cylinder comparison**: removes `[T2Space X]`,
`[ParacompactSpace X]`, and `IsTopologicalBasis` from
`simplicialGeometricWeakEquivalences_singRealToRelSing_cellular` on the open `F_σ` site
`paracompactOpens X`. -/
private theorem simplicialGeometricWeakEquivalences_singRealToRelSing_cellular_openFσ
    {X : TopCat.{u}} {V : Type u} [LinearOrder V]
    {F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (ι : F ⟶ (Functor.const (paracompactOpens X)ᵒᵖ).obj (orderedSimplex V)) [Mono ι]
    (hSupp : ∀ V₀ : Finset V, V₀.Nonempty →
      ∃ U : paracompactOpens X, ∀ U' : paracompactOpens X,
        U' ≤ U ↔ orderedSubSimplex V₀ ≤ Subcomplex.range (ι.app (op U')))
    (hSheaf :
      letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
        (F ⋙ SSet.toTop ⋙ TopCat.toSSet)) :
    ∀ U : paracompactOpens X,
      simplicialGeometricWeakEquivalences
        ((singRealToRelSing ι (paracompactOpens_inf_mem X)).app (op U)) := by
  classical
  let B := paracompactOpens X
  have hInter : ∀ S : Finset B, RealizedCoveringNerve.intersection (id : B → B) S ∈ B :=
    intersection_mem_paracompactOpens X
  have hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B := paracompactOpens_inf_mem X
  let : SemilatticeInf B := basisOpensSemilatticeInf hInter
  let : MetricSpace (WeightL1 V) := weightL1MetricSpace V
  intro U
  let F_sing : Bᵒᵖ ⥤ SSet.{u} := F ⋙ SSet.toTop ⋙ TopCat.toSSet
  let R_sing : Bᵒᵖ ⥤ SSet.{u} := relativeSingularBasisPresheaf B (RelativeRealization.obj F)
  let η : F_sing ⟶ R_sing := singRealToRelSing ι hInter2
  have hKanF : ∀ W : Bᵒᵖ, (F_sing.obj W).KanComplex := fun W ↦ singularSet_kanComplex _
  have hKanR : ∀ W : Bᵒᵖ, (R_sing.obj W).KanComplex := fun W ↦
    relativeSingularSet_kanComplex (RelativeRealization.obj F) W.unop.1
  have : (F_sing.obj (op U)).KanComplex := hKanF (op U)
  have : (R_sing.obj (op U)).KanComplex := hKanR (op U)
  -- Case 1: `U` is empty (`U.1 = ⊥`). Both sides are weakly contractible!
  by_cases hEmpty : IsEmpty U.1
  · have hUbot : U = ⟨⊥, empty_mem_paracompactOpenBasis⟩ := by
      apply Subtype.ext; apply Opens.ext; ext x
      exact ⟨fun hx ↦ hEmpty.false ⟨x, hx⟩, fun hx ↦ False.elim hx⟩
    subst hUbot
    have hWC_F : IsWeaklyContractible (F_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)) := by
      have hF_sheaf : IsHomotopySheaf (basisOpensCover (B := B)) F :=
        (isHomotopySheaf_iff_singReal _ F).2 hSheaf
      have hWC0 := isWeaklyContractible_bot_of_isHomotopySheaf hInter
        empty_mem_paracompactOpenBasis F hF_sheaf
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (simplicialGeometricWeakEquivalences_unit _)).1 hWC0
    have hTerm_R : IsTerminal (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)) := by
      refine IsTerminal.ofUniqueHom (fun K ↦ {
        app := fun m ↦ TypeCat.ofHom fun _ ↦
          ⟨⟨fun q ↦ False.elim q.1.2, continuous_iff_continuousAt.2 fun q ↦ False.elim q.1.2⟩,
            fun q ↦ False.elim q.1.2⟩
        naturality := fun _ _ _ ↦ by
          apply ConcreteCategory.hom_ext; intro _
          apply Subtype.ext; ext q; exact False.elim q.1.2 }) ?_
      intro K f
      apply NatTrans.ext; funext m
      apply ConcreteCategory.hom_ext; intro x
      apply Subtype.ext; ext q; exact False.elim q.1.2
    have hWC_R : IsWeaklyContractible (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)) := by
      let e : R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩) ≅ (Δ[0] : SSet.{u}) :=
        IsTerminal.uniqueUpToIso hTerm_R stdSimplex.isTerminalObj₀
      exact (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences
        (isWeakHomotopyEquivalence_of_isIso (toTop.map e.hom))).2
        (isWeaklyContractible_stdSimplex ⦋0⦌)
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from (F_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hWC_F
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)))) :=
      (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).1 hWC_R
    have hComp : LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (η.app (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩))) =
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from (F_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩))) := by
      rw [← Functor.map_comp, stdSimplex.isTerminalObj₀.hom_ext
        (_ ≫ stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)]
    have : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (η.app (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)) ≫
        LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
          (stdSimplex.isTerminalObj₀.from (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩)))) := by
      rw [hComp]; infer_instance
    exact IsIso.of_isIso_comp_right _
      (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (stdSimplex.isTerminalObj₀.from (R_sing.obj (op ⟨⊥, empty_mem_paracompactOpenBasis⟩))))
  -- Case 2: `U` is nonempty. Apply the local-cylinder criterion via the metric curve space `M`.
  have hNonemptyU : Nonempty U.1 := not_isEmpty_iff.1 hEmpty
  apply simplicialGeometricWeakEquivalences_of_local_cylinder_lifting (η.app (op U))
  intro n f g hfg
  let g_s : RelativeSingularSimplex (RelativeRealization.obj F) U.1 ⦋n⦌ := SSet.yonedaEquiv g
  let Δn := StdSimplex ℝ (Fin (n + 1))
  have : T2Space Δn := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).t2Space
  have : CompactSpace Δn := StdSimplex.compactSpace ℝ (Fin (n + 1))
  have : ParacompactSpace Δn := paracompact_of_compact
  have hωCont : Continuous (fun z : RelativeRealization.Space F ↦ WeightL1.mk (relWeights ι z)) :=
    continuous_weightL1_relWeights ι
  have hωgCont : Continuous (fun q : U.1 × Δn ↦ WeightL1.mk (relWeights ι (g_s.val q))) :=
    hωCont.comp g_s.val.continuous
  -- Auxiliary metric space `M = C_b(Δⁿ, WeightL1 V)` (metric, hence T2 and paracompact!).
  let M := BoundedContinuousFunction Δn (WeightL1 V)
  let : MetricSpace M := inferInstance
  have : T2Space M := inferInstance
  have : ParacompactSpace M := inferInstance
  -- Continuous curve map `h : U.1 → M`, `x ↦ (z ↦ ω(g(x, z)))`.
  let hFun (x : U.1) : M :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z ↦ WeightL1.mk (relWeights ι (g_s.val (x, z))),
        hωgCont.comp (continuous_const.prodMk continuous_id)⟩
  have hFunCont : Continuous hFun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hPoint : ∀ z₀ : Δn, ∃ (O₁ : Set U.1) (O₂ : Set Δn),
        IsOpen O₁ ∧ IsOpen O₂ ∧ x₀ ∈ O₁ ∧ z₀ ∈ O₂ ∧
        ∀ x ∈ O₁, ∀ z ∈ O₂,
          dist (WeightL1.mk (relWeights ι (g_s.val (x, z))))
            (WeightL1.mk (relWeights ι (g_s.val (x₀, z₀)))) < ε / 3 := by
      intro z₀
      have hOpen : IsOpen ((fun q : U.1 × Δn ↦
          WeightL1.mk (relWeights ι (g_s.val q))) ⁻¹'
          Metric.ball (WeightL1.mk (relWeights ι (g_s.val (x₀, z₀)))) (ε / 3)) :=
        Metric.isOpen_ball.preimage hωgCont
      have hMem : (x₀, z₀) ∈ (fun q : U.1 × Δn ↦
          WeightL1.mk (relWeights ι (g_s.val q))) ⁻¹'
          Metric.ball (WeightL1.mk (relWeights ι (g_s.val (x₀, z₀)))) (ε / 3) := by
        simp [Metric.mem_ball, show 0 < ε / 3 by linarith]
      obtain ⟨O₁, O₂, hO₁, hO₂, hx₀, hz₀, hSub⟩ := isOpen_prod_iff.1 hOpen x₀ z₀ hMem
      exact ⟨O₁, O₂, hO₁, hO₂, hx₀, hz₀, fun x hx z hz ↦ hSub ⟨hx, hz⟩⟩
    choose O₁ O₂ hO₁ hO₂ hx₀ hz₀ hSmall using hPoint
    obtain ⟨tFin, htCov⟩ := isCompact_univ.elim_finite_subcover O₂ hO₂
      (fun z _ ↦ Set.mem_iUnion.2 ⟨z, hz₀ z⟩)
    let N : Set U.1 := ⋂ z ∈ tFin, O₁ z
    have hNopen : IsOpen N := isOpen_biInter_finset fun z _ ↦ hO₁ z
    have hx₀N : x₀ ∈ N := Set.mem_iInter₂.2 fun z _ ↦ hx₀ z
    refine Filter.mem_of_superset (hNopen.mem_nhds hx₀N) fun x hxN ↦ ?_
    have hle : dist (hFun x) (hFun x₀) ≤ 2 * ε / 3 := by
      rw [BoundedContinuousFunction.dist_le (by linarith)]
      intro z
      have hz := htCov (Set.mem_univ z)
      simp only [Set.mem_iUnion, exists_prop] at hz
      obtain ⟨z₀, hz₀t, hzO₂⟩ := hz
      have h1 : dist (hFun x z) (hFun x₀ z₀) < ε / 3 :=
        hSmall z₀ x (Set.mem_iInter₂.1 hxN z₀ hz₀t) z hzO₂
      have h2 : dist (hFun x₀ z) (hFun x₀ z₀) < ε / 3 :=
        hSmall z₀ x₀ (hx₀ z₀) z hzO₂
      calc dist (hFun x z) (hFun x₀ z)
          ≤ dist (hFun x z) (hFun x₀ z₀) + dist (hFun x₀ z₀) (hFun x₀ z) := dist_triangle _ _ _
        _ = dist (hFun x z) (hFun x₀ z₀) + dist (hFun x₀ z) (hFun x₀ z₀) := by rw [dist_comm (hFun x₀ z₀)]
        _ ≤ ε / 3 + ε / 3 := by linarith
        _ = 2 * ε / 3 := by ring
    show dist (hFun x) (hFun x₀) < ε
    linarith
  let hMap : C(U.1, M) := ⟨hFun, hFunCont⟩
  -- For every `a : M`, build finite vertex set `Vof a`, template partition `ρ a : PartitionOfUnity (Vof a) Δn`,
  -- and radius `ε_a > 0` so that `b ∈ B_M(a, ε_a)` keeps `b(z)_v > 0` on `tsupport (ρ a v)`.
  have hTemplate : ∀ a : M,
      ∃ (Va : Finset V) (ρa : PartitionOfUnity Va Δn) (εa : ℝ),
        0 < εa ∧
        ∀ (b : M), b ∈ Metric.ball a εa →
          ∀ (v : Va) (z : Δn), z ∈ tsupport (ρa v) → 0 < (b z).toSimplex.weights v.1 := by
    intro a
    have hCovPt : ∀ z : Δn, ∃ v : V, 0 < (a z).toSimplex.weights v := by
      intro z
      have htot := (a z).toSimplex.total
      have hne : (a z).toSimplex.weights.support.Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty] at hE
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      obtain ⟨v, hv⟩ := hne
      exact ⟨v, lt_of_le_of_ne ((a z).toSimplex.nonneg v)
        (Ne.symm (Finsupp.mem_support_iff.1 hv))⟩
    let Wv (v : V) : Set Δn := (fun z : Δn ↦ (a z).toSimplex.weights v) ⁻¹' Set.Ioi 0
    have hWvOpen (v : V) : IsOpen (Wv v) :=
      isOpen_Ioi.preimage ((continuous_weightL1_coord v).comp a.continuous)
    obtain ⟨Va, hVaCov⟩ := isCompact_univ.elim_finite_subcover Wv hWvOpen
      (fun z _ ↦ by obtain ⟨v, hv⟩ := hCovPt z; exact Set.mem_iUnion.2 ⟨v, hv⟩)
    have hVaCov' : Set.univ ⊆ ⋃ v : Va, Wv v.1 := fun z hz ↦ by
      have h := hVaCov hz
      simp only [Set.mem_iUnion, exists_prop] at h ⊢
      obtain ⟨v, hvVa, hvz⟩ := h
      exact ⟨⟨v, hvVa⟩, hvz⟩
    obtain ⟨ρa, hρaSub⟩ := PartitionOfUnity.exists_isSubordinate (X := Δn) isClosed_univ
      (fun v : Va ↦ Wv v.1) (fun v ↦ hWvOpen v.1) hVaCov'
    -- Positive margin `δ v > 0` for each `v : Va`.
    have hMargin : ∀ v : Va, ∃ δ : ℝ, 0 < δ ∧
        ∀ z ∈ tsupport (ρa v), δ ≤ (a z).toSimplex.weights v.1 := by
      intro v
      by_cases hne : (tsupport (ρa v)).Nonempty
      · have hComp : IsCompact (tsupport (ρa v)) := (isClosed_tsupport _).isCompact
        have hCont : ContinuousOn (fun z : Δn ↦ (a z).toSimplex.weights v.1) (tsupport (ρa v)) :=
          ((continuous_weightL1_coord v.1).comp a.continuous).continuousOn
        obtain ⟨z₀, hz₀, hmin⟩ := hComp.exists_isMinOn hne hCont
        have hpos : 0 < (a z₀).toSimplex.weights v.1 := hρaSub v hz₀
        exact ⟨(a z₀).toSimplex.weights v.1, hpos, fun z hz ↦ hmin hz⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, zero_lt_one, fun z hz ↦ by rw [hne] at hz; exact False.elim hz⟩
    choose δ hδpos hδle using hMargin
    have hImgNe : (Finset.univ.image δ).Nonempty := by
      let z0 : Δn := ⟨Finsupp.single (0 : Fin (n + 1)) 1,
        fun j ↦ by by_cases hj : j = 0 <;> simp [hj], by simp⟩
      obtain ⟨v, _⟩ := Set.mem_iUnion.1 (hVaCov' (Set.mem_univ z0))
      exact ⟨δ v, Finset.mem_image_of_mem δ (Finset.mem_univ v)⟩
    let εa : ℝ := (Finset.univ.image δ).min' hImgNe
    have hεa_pos : 0 < εa := by
      obtain ⟨v, _, hv⟩ := Finset.mem_image.1 (Finset.min'_mem (Finset.univ.image δ) hImgNe)
      dsimp only [εa]; rw [← hv]; exact hδpos v
    refine ⟨Va, ρa, εa, hεa_pos, fun b hb v z hz ↦ ?_⟩
    have hεle : εa ≤ δ v := Finset.min'_le _ (δ v) (Finset.mem_image_of_mem δ (Finset.mem_univ v))
    have hdist_lt : dist (b z) (a z) < εa :=
      lt_of_le_of_lt (BoundedContinuousFunction.dist_coe_le_dist z) hb
    have habs : |(b z).toSimplex.weights v.1 - (a z).toSimplex.weights v.1| < εa :=
      lt_of_le_of_lt (abs_sub_le_weightL1Dist (b z) (a z) v.1) hdist_lt
    have hδz : δ v ≤ (a z).toSimplex.weights v.1 := hδle v z hz
    have hsub := (abs_lt.1 habs).1
    linarith
  choose Vof ρ εof hεpos hBallPos using hTemplate
  -- Cover `M` by open balls `O_a = B_M(a, εof a)` and choose a locally finite partition of unity `ρM`.
  let O (a : M) : Set M := Metric.ball a (εof a)
  have hOopen (a : M) : IsOpen (O a) := Metric.isOpen_ball
  have hOcov : Set.univ ⊆ ⋃ a : M, O a := fun a _ ↦
    Set.mem_iUnion.2 ⟨a, Metric.mem_ball_self (hεpos a)⟩
  obtain ⟨ρM, hρMSub⟩ := PartitionOfUnity.exists_isSubordinate (X := M) isClosed_univ O hOopen hOcov
  -- Pull back the ball cover to `B = paracompactOpens X` and the partition `ρM` to `U.1`.
  let s : M → B := fun a ↦
    ⟨⟨Subtype.val '' (hMap ⁻¹' O a),
      U.1.isOpen.isOpenMap_subtype_val _ ((hOopen a).preimage hMap.continuous)⟩,
      mem_paracompactOpenBasis_of_preimage_ball U.2 hMap.continuous a (hεpos a)⟩
  have hs : ∀ a : M, s a ≤ U := fun a x hx ↦ by
    obtain ⟨⟨x', hx'⟩, _, rfl⟩ := hx; exact hx'
  have hMemSa : ∀ (a : M) (y : U.1), y.1 ∈ (s a).1 ↔ hMap y ∈ O a := fun a y ↦ by
    constructor
    · rintro ⟨⟨y', hy'⟩, hyO, heq⟩
      have : y = ⟨y', hy'⟩ := Subtype.ext heq.symm
      rwa [this]
    · intro hyO
      exact ⟨y, hyO, rfl⟩
  have hWpos : ∀ (a : M) (v : Vof a) (z : Δn), z ∈ tsupport (ρ a v) →
      ∀ y : (s a).1, 0 < (relWeights ι (g_s.val (⟨y.1, hs a y.2⟩, z))).weights v.1 := by
    intro a v z hz y
    have hyO : hMap ⟨y.1, hs a y.2⟩ ∈ O a := (hMemSa a ⟨y.1, hs a y.2⟩).1 y.2
    exact hBallPos a (hMap ⟨y.1, hs a y.2⟩) hyO v z hz
  let χ : PartitionOfUnity M U.1 := pullbackPartitionOfUnity ρM hMap
  have hχSub : χ.IsSubordinate (RealizedCoveringNerve.coverOn s) := by
    intro a y hy
    have hyM : hMap y ∈ tsupport (ρM a) := tsupport_pullbackPartitionOfUnity_subset ρM hMap a hy
    have hyO : hMap y ∈ O a := hρMSub a hyM
    exact (hMemSa a y).2 hyO
  -- Step 2: Set up the covering-nerve comparison square `(A', B', r₁, r₂, p')` indexed by `M`.
  let : LinearOrder M := linearOrderOfSTO WellOrderingRel
  let S : Set B := Set.ofPred fun W : B ↦ ∃ a : M, W ≤ s a
  have hS : IsLowerSet S := fun _ _ hle ⟨a, ha⟩ ↦ ⟨a, hle.trans ha⟩
  have hSU : ∀ W ∈ S, W ≤ U := fun _ ⟨a, ha⟩ ↦ ha.trans (hs a)
  have hGen : GeneratesCoveringSieve s S := fun _ ↦ Iff.rfl
  have hCov : basisOpensCover U S := fun x ↦ by
    exact ⟨s (hMap x), ⟨hMap x, le_rfl⟩, (hMemSa (hMap x) x).2 (Metric.mem_ball_self (hεpos (hMap x)))⟩
  let A' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) F_sing
  let B' : SSet.{u} := simplicialPresheafMappingSpace (coveringNervePresheaf s) R_sing
  have hKanA' : A'.KanComplex := kanComplex_coveringNerveEval s F_sing hKanF
  have hKanB' : B'.KanComplex := kanComplex_coveringNerveEval s R_sing hKanR
  let r₁ : F_sing.obj (op U) ⟶ A' := coveringNerveRestriction F_sing hs
  let r₂ : R_sing.obj (op U) ⟶ B' := coveringNerveRestriction R_sing hs
  let p' : A' ⟶ B' := coveringNerveEval_postcomp s η
  have hSqComm : η.app (op U) ≫ r₂ = r₁ ≫ p' := coveringNerveRestriction_comp_postcomp hs η
  have hr₁ : simplicialGeometricWeakEquivalences r₁ :=
    (isLocalAtCoveringSieve_iff_coveringNerveRestriction F_sing hKanF hS hSU hGen).1
      (hSheaf U S hS hSU hCov)
  -- `hr₂` uses the supplied subordinate partition `χ` directly (no paracompactness/T2 on `X`!).
  have hBInter : RealizedCoveringNerve.HasIntersections s := fun T _ ↦
    biInter_finset_mem_paracompactOpenBasis T (fun a ↦ ((s a).1 : Set X)) (fun a _ ↦ (s a).2)
  have hContr : RealizedCoveringNerve.HasFiberwiseContraction s hs :=
    RealizedCoveringNerve.contractionOfPartition s χ hBInter hχSub hs
  have hr₂ : simplicialGeometricWeakEquivalences r₂ :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (relativeSingular_coveringNerveRestriction_hasSimplicialHomotopyInverse s hs
        (RelativeRealization.obj F) hContr)
  -- Step 3: Barycentric target map `bTarget u σ` on any `(W, m, u, σ)`.
  let targetWeight {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) : ℝ :=
    ∑ j : Fin (m.len + 1),
      t.weights j *
        if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
          ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
        else 0
  let Vu {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m)) : Finset V :=
    Finset.univ.biUnion fun j : Fin (m.len + 1) ↦ Vof (orderedSimplexEquiv m u j).1
  have hTargetWeight_zero_of_notMem {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) {v : V} (hv : v ∉ Vu u) :
      targetWeight u σ t v = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hvj : v ∉ Vof (orderedSimplexEquiv m u j).1 := fun h ↦
      hv (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h⟩)
    simp [hvj]
  have hTargetWeight_nonneg {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) :
      0 ≤ targetWeight u σ t v := by
    apply Finset.sum_nonneg; intro j _
    apply mul_nonneg (t.nonneg j)
    split_ifs with hv
    · exact (ρ _).nonneg ⟨v, hv⟩ _
    · exact le_rfl
  have hTargetWeight_sum {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) :
      ∑ v : Vu u, targetWeight u σ t v.1 = 1 := by
    simp only [targetWeight]
    rw [Finset.sum_comm]
    calc ∑ j : Fin (m.len + 1), ∑ v : Vu u, t.weights j *
            (if hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1 then
              ρ (orderedSimplexEquiv m u j).1 ⟨v.1, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
            else 0)
        = ∑ j : Fin (m.len + 1), t.weights j * 1 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          let xj := (orderedSimplexEquiv m u j).1
          have hSum1 : ∑ v : Vof xj, ρ xj v (t.map (stdSimplex.objEquiv σ).toOrderHom) = 1 := by
            have := (ρ xj).sum_eq_one (Set.mem_univ (t.map (stdSimplex.objEquiv σ).toOrderHom))
            rwa [finsum_eq_sum_of_fintype] at this
          rw [← hSum1]
          let gFun : V → ℝ := fun w ↦
            if hv : w ∈ Vof xj then
              ρ xj ⟨w, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
            else 0
          calc ∑ v : Vu u, gFun v.1
              = ∑ v ∈ Vu u, gFun v := Finset.sum_coe_sort (Vu u) gFun
            _ = ∑ v ∈ Vof xj, gFun v := by
                symm
                refine Finset.sum_subset
                  (Finset.subset_biUnion_of_mem (fun k : Fin (m.len + 1) ↦
                    Vof (orderedSimplexEquiv m u k).1) (Finset.mem_univ j)) ?_
                intro w _ hw
                simp [gFun, hw]
            _ = ∑ v : Vof xj, gFun v.1 := (Finset.sum_coe_sort (Vof xj) gFun).symm
            _ = ∑ v : Vof xj, ρ xj v (t.map (stdSimplex.objEquiv σ).toOrderHom) := by
                refine Finset.sum_congr rfl fun v _ ↦ by simp [gFun, v.2]
      _ = 1 := by
          simp only [mul_one]
          have := t.total; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at this
  have hTargetWeight_cont {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)) (v : V) :
      Continuous (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦ targetWeight u σ t v) := by
    let term (j : Fin (m.len + 1)) (t : StdSimplex ℝ (Fin (m.len + 1))) : ℝ :=
      t.weights j *
        if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
          ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩ (t.map (stdSimplex.objEquiv σ).toOrderHom)
        else 0
    have hterm : ∀ j, Continuous (term j) := fun j ↦ by
      refine (StdSimplex.continuous_weights_apply ℝ j).mul ?_
      by_cases hv : v ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hv, ↓reduceDIte]
        exact (ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩).continuous.comp
          (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom)
      · simp only [hv, ↓reduceDIte]
        exact continuous_const
    change Continuous (fun t : StdSimplex ℝ (Fin (m.len + 1)) ↦ ∑ j ∈ Finset.univ, term j t)
    refine Finset.induction_on (Finset.univ : Finset (Fin (m.len + 1)))
      (by simpa using (continuous_const : Continuous (fun _ : StdSimplex ℝ (Fin (m.len + 1)) ↦ (0 : ℝ))))
      (fun a sFin ha hsFin ↦ ?_)
    exact ((hterm a).add hsFin).congr fun t ↦ (Finset.sum_insert (f := fun j ↦ term j t) ha).symm
  have hTargetWeight_pos {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V)
      (hpos : 0 < targetWeight u σ t v) :
      ∃ j : Fin (m.len + 1), ∃ hv : v ∈ Vof (orderedSimplexEquiv m u j).1,
        t.map (stdSimplex.objEquiv σ).toOrderHom ∈
          tsupport (ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩) := by
    by_contra hAll
    push Not at hAll
    have hZero : targetWeight u σ t v = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hv : v ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hv, ↓reduceDIte]
        have hNotMem := hAll j hv
        have hZeroρ : ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩
            (t.map (stdSimplex.objEquiv σ).toOrderHom) = 0 :=
          image_eq_zero_of_notMem_tsupport hNotMem
        rw [hZeroρ, mul_zero]
      · simp [hv]
    linarith
  have hTargetWeight_map {W : B} {m' m : SimplexCategory} (θ : m' ⟶ m)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t' : StdSimplex ℝ (Fin (m'.len + 1))) (v : V) :
      targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
          ((Δ[n] : SSet.{u}).map θ.op σ) t' v =
        targetWeight u σ (t'.map θ.toOrderHom) v := by
    let term (j : Fin (m.len + 1)) : ℝ :=
      if hv : v ∈ Vof (orderedSimplexEquiv m u j).1 then
        ρ (orderedSimplexEquiv m u j).1 ⟨v, hv⟩
          ((t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom)
      else 0
    have hMapσ : t'.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map θ.op σ)).toOrderHom =
        (t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom := by
      rw [StdSimplex.map_map]; rfl
    have hLhs : targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
        ((Δ[n] : SSet.{u}).map θ.op σ) t' v =
        ∑ k : Fin (m'.len + 1), t'.weights k * term (θ.toOrderHom k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hMapσ]
      rfl
    rw [hLhs]
    change ∑ k : Fin (m'.len + 1), t'.weights k * term (θ.toOrderHom k) =
      ∑ j : Fin (m.len + 1), (t'.map θ.toOrderHom).weights j * term j
    have hRhs : ∀ j : Fin (m.len + 1), (t'.map θ.toOrderHom).weights j * term j =
        ∑ k : Fin (m'.len + 1), if θ.toOrderHom k = j then t'.weights k * term j else 0 := by
      intro j
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self]), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    simp_rw [hRhs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  have hWU_of_u {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m)) : W ≤ U :=
    (orderedSimplexEquiv m u 0).2.trans (hs (orderedSimplexEquiv m u 0).1)
  have hSupport_of_pos_g {W : B} (hWU : W ≤ U) (z : Δn) {S₀ : Finset V} (hS₀ : S₀.Nonempty)
      (hPos : ∀ v ∈ S₀, ∀ y : W.1,
        0 < (relWeights ι (g_s.val (⟨y.1, hWU y.2⟩, z))).weights v) :
      orderedSubSimplex S₀ ≤ Subcomplex.range (ι.app (op W)) := by
    obtain ⟨Wmax, hWmax⟩ := hSupp S₀ hS₀
    refine (hWmax W).1 ?_
    intro y hy
    have hMem := base_mem_support_of_pos_weights ι hWmax
      (g_s.val (⟨y, hWU hy⟩, z)) (fun v hv ↦ hPos v hv ⟨y, hy⟩)
    have hBase : RelativeRealization.base F (g_s.val (⟨y, hWU hy⟩, z)) = y :=
      g_s.property (⟨y, hWU hy⟩, z)
    rwa [hBase] at hMem
  let bTarget {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)) : C(StdSimplex ℝ (Fin (m.len + 1)), StdSimplex ℝ (Vu u)) :=
    { toFun := fun t ↦
        ⟨Finsupp.equivFunOnFinite.symm (fun v : Vu u ↦ targetWeight u σ t v.1),
          fun v ↦ hTargetWeight_nonneg u σ t v.1,
          by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            exact hTargetWeight_sum u σ t⟩
      continuous_toFun := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Vu u)).continuous_iff]
        exact continuous_pi fun v ↦ hTargetWeight_cont u σ v.1 }
  have hbTarget_map {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) :
      ((bTarget u σ t).map Subtype.val).weights v = targetWeight u σ t v := by
    rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
      Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
    by_cases hv : v ∈ Vu u
    · change ∑ w : Vu u, (if w.1 = v then targetWeight u σ t w.1 else 0) = _
      rw [Finset.sum_eq_single (⟨v, hv⟩ : Vu u)]
      · simp
      · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hTargetWeight_zero_of_notMem u σ t hv]
      apply Finset.sum_eq_zero; intro w _
      simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
  -- Step 4: Construct `Ψ_top : presheafTensor (coveringNervePresheaf s) Δ[n] ⟶ F_sing`.
  have hTopExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m)),
      ∃ ψ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op W)|),
        ∀ (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (orderedRealWeights V (toTop.map (ι.app (op W)) (ψ t))).weights v =
            targetWeight u σ t v := by
    intro W m u σ
    obtain ⟨ψ, hψ⟩ := exists_finiteTargetToReal ι W (bTarget u σ) (fun t ↦ by
      have hne : ((bTarget u σ t).weights.support.image Subtype.val).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hE
        have htot := (bTarget u σ t).total
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      refine hSupport_of_pos_g (hWU_of_u u) (t.map (stdSimplex.objEquiv σ).toOrderHom) hne ?_
      intro v hv y
      obtain ⟨w, hwSupp, rfl⟩ := Finset.mem_image.1 hv
      have hpos : 0 < targetWeight u σ t w.1 :=
        lt_of_le_of_ne (hTargetWeight_nonneg u σ t w.1)
          (Ne.symm (Finsupp.mem_support_iff.1 hwSupp))
      obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t w.1 hpos
      have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
      exact hWpos (orderedSimplexEquiv m u j).1 ⟨w.1, hvj⟩
        (t.map (stdSimplex.objEquiv σ).toOrderHom) hjMem ⟨y.1, hW_le_sj y.2⟩)
    exact ⟨ψ, fun t v ↦ by rw [hψ t, hbTarget_map]⟩
  let Ψ_top : presheafTensor (coveringNervePresheaf s) (Δ[n] : SSet.{u}) ⟶ F_sing :=
    { app W :=
        { app m := ↾fun p ↦
            (TopCat.toSSetObjEquiv |F.obj W| m).symm
              (Classical.choose (hTopExists W.unop m.unop p.1 p.2))
          naturality m m' θ := by
            apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
            apply (TopCat.toSSetObjEquiv |F.obj W| m').injective
            ext t'
            apply injective_orderedRealWeights_comp (ι.app W)
            apply StdSimplex.weights_inj.1; ext v
            change (orderedRealWeights V (toTop.map (ι.app W)
                (Classical.choose (hTopExists W.unop m'.unop _ _) t'))).weights v =
              (orderedRealWeights V (toTop.map (ι.app W)
                (Classical.choose (hTopExists W.unop m.unop u σ) (t'.map θ.unop.toOrderHom)))).weights v
            rw [(Classical.choose_spec (hTopExists W.unop m'.unop _ _)) t' v,
              (Classical.choose_spec (hTopExists W.unop m.unop u σ)) _ v]
            exact hTargetWeight_map θ.unop u σ t' v }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
        apply (TopCat.toSSetObjEquiv |F.obj W₁| m).injective
        ext t
        apply injective_orderedRealWeights_comp (ι.app W₁)
        apply StdSimplex.weights_inj.1; ext v
        have hNat : toTop.map (F.map k) ≫ toTop.map (ι.app W₁) = toTop.map (ι.app W₂) := by
          rw [← toTop.map_comp, ι.naturality k]; exact congrArg toTop.map (Category.comp_id _)
        change (orderedRealWeights V (toTop.map (ι.app W₁)
            (Classical.choose (hTopExists W₁.unop m.unop _ σ) t))).weights v =
          (orderedRealWeights V ((toTop.map (F.map k) ≫ toTop.map (ι.app W₁))
            (Classical.choose (hTopExists W₂.unop m.unop u σ) t))).weights v
        rw [hNat, (Classical.choose_spec (hTopExists W₁.unop m.unop _ σ)) t v,
          (Classical.choose_spec (hTopExists W₂.unop m.unop u σ)) t v]
        rfl }
  -- Step 5: Boundary comparison between `f` and `g_s` on `∂Δ[n]`.
  have hBoundaryWeights : ∀ (m : SimplexCategory)
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (y : U.1) (t : StdSimplex ℝ (Fin (m.len + 1))),
      relWeights ι (g_s.val (y, t.map (stdSimplex.objEquiv ((∂Δ[n]).ι.app (op m) σb)).toOrderHom)) =
        orderedRealWeights V (toTop.map (ι.app (op U))
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t)) := by
    intro m σb y t
    have hfgm := ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op m)) σb
    have hVal : ((η.app (op U)).app (op m) (f.app (op m) σb)).val (y, t) =
        (g.app (op m) ((∂Δ[n]).ι.app (op m) σb)).val (y, t) :=
      congrArg (fun a : RelativeSingularSimplex (RelativeRealization.obj F) U.1 m ↦
        a.val (y, t)) hfgm
    have hRhs : ((g.app (op m) ((∂Δ[n]).ι.app (op m) σb)).val (y, t)) =
        g_s.val (y, t.map (stdSimplex.objEquiv ((∂Δ[n]).ι.app (op m) σb)).toOrderHom) := by
      have hgEq : g = SSet.yonedaEquiv.symm g_s := (SSet.yonedaEquiv.symm_apply_apply g).symm
      rw [hgEq, SSet.yonedaEquiv_symm_app]
      rfl
    rw [← hRhs, ← hVal]
    exact (Classical.choose_spec (exists_realSectionToRel ι hInter2 U
      (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)))).2 (y, t)
  -- Step 6: Construct `Ψ_side : presheafTensor (coveringNervePresheaf s) (∂Δ[n] ⊗ Δ[1]) ⟶ F_sing`.
  let sideWeight {W : B} {m : SimplexCategory}
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m))
      (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V) : ℝ :=
    (1 - (parameter τ t : ℝ)) *
        (orderedRealWeights V (toTop.map (ι.app (op U))
          (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t))).weights v +
      (parameter τ t : ℝ) * targetWeight u ((∂Δ[n]).ι.app (op m) σb) t v
  have hSideExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σb : (∂Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m)),
      ∃ ψ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op W)|),
        ∀ (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (orderedRealWeights V (toTop.map (ι.app (op W)) (ψ t))).weights v =
            sideWeight u σb τ t v := by
    intro W m u σb τ
    let σ := (∂Δ[n]).ι.app (op m) σb
    let f_σ : C(StdSimplex ℝ (Fin (m.len + 1)), |F.obj (op U)|) :=
      TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
    have : CompactSpace (StdSimplex ℝ (Fin (m.len + 1))) :=
      StdSimplex.compactSpace ℝ (Fin (m.len + 1))
    have hCompImg : IsCompact (Set.range f_σ) := isCompact_range f_σ.continuous
    let ePos := Equiv.ofBijective _ (bijective_positive_realizationPoint (F.obj (op U)))
    let cellOf : |F.obj (op U)| → (F.obj (op U)).N := fun z ↦ (ePos.symm z).1
    have hFinCells : (cellOf '' Set.range f_σ).Finite :=
      finite_cells_of_isCompact (ι.app (op U)) hCompImg
    let Vf : Finset V :=
      hFinCells.toFinset.biUnion fun c ↦
        Finset.univ.image (orderedSimplexEquiv ⦋c.dim⦌
          (((ι.app (op U)).app (op ⦋c.dim⦌)) c.simplex))
    have hVfSupp : ∀ t, (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights.support ⊆ Vf := by
      intro t v hv
      have hcell : cellOf (f_σ t) ∈ hFinCells.toFinset :=
        hFinCells.mem_toFinset.2 ⟨f_σ t, Set.mem_range_self t, rfl⟩
      let c := cellOf (f_σ t)
      let w := (ePos.symm (f_σ t)).2
      have hpt : realizationPoint c.simplex w.1 = f_σ t := ePos.apply_symm_apply (f_σ t)
      rw [← hpt, realizationPoint_naturality, orderedRealWeights_realizationPoint,
        StdSimplex.weights_map, Finsupp.support_mapDomain_of_nonneg (fun i ↦ w.1.nonneg i)] at hv
      refine Finset.mem_biUnion.2 ⟨c, hcell, ?_⟩
      exact Finset.image_subset_image (Finset.subset_univ _) hv
    let Vside : Finset V := Vf ∪ Vu u
    have hSideZero : ∀ t, ∀ v ∉ Vside, sideWeight u σb τ t v = 0 := by
      intro t v hv
      have hv1 : v ∉ Vf := fun h ↦ hv (Finset.mem_union_left _ h)
      have hv2 : v ∉ Vu u := fun h ↦ hv (Finset.mem_union_right _ h)
      have h1 : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v = 0 :=
        Finsupp.notMem_support_iff.1 (fun h ↦ hv1 (hVfSupp t h))
      have h2 : targetWeight u σ t v = 0 := hTargetWeight_zero_of_notMem u σ t hv2
      dsimp only [sideWeight]
      change (1 - (parameter τ t : ℝ)) *
          (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v +
        (parameter τ t : ℝ) * targetWeight u σ t v = 0
      rw [h1, h2]; ring
    let bSide : C(StdSimplex ℝ (Fin (m.len + 1)), StdSimplex ℝ Vside) :=
      { toFun := fun t ↦
          ⟨Finsupp.equivFunOnFinite.symm (fun v : Vside ↦ sideWeight u σb τ t v.1),
            fun v ↦ add_nonneg
              (mul_nonneg (sub_nonneg.2 (parameter τ t).2.2)
                ((orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).nonneg v.1))
              (mul_nonneg (parameter τ t).2.1 (hTargetWeight_nonneg u σ t v.1)),
            by
              rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
              change ∑ v : Vside, sideWeight u σb τ t v.1 = 1
              simp only [sideWeight, Finset.sum_add_distrib, ← Finset.mul_sum]
              have hS1 : ∑ v : Vside,
                  (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v.1 = 1 := by
                rw [Finset.sum_coe_sort Vside (fun v ↦
                  (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v)]
                have hSub : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights.support ⊆
                    Vside := (hVfSupp t).trans Finset.subset_union_left
                rw [← Finset.sum_subset hSub (fun v _ hv ↦ Finsupp.notMem_support_iff.1 hv)]
                exact (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).total
              have hS2 : ∑ v : Vside, targetWeight u σ t v.1 = 1 := by
                rw [Finset.sum_coe_sort Vside (fun v ↦ targetWeight u σ t v),
                  ← Finset.sum_subset Finset.subset_union_right
                    (fun v _ hv ↦ hTargetWeight_zero_of_notMem u σ t hv),
                  ← Finset.sum_coe_sort (Vu u) (fun v ↦ targetWeight u σ t v)]
                exact hTargetWeight_sum u σ t
              change (1 - (parameter τ t : ℝ)) * _ + (parameter τ t : ℝ) * _ = 1
              rw [hS1, hS2]; ring⟩
        continuous_toFun := by
          rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ Vside).continuous_iff]
          refine continuous_pi fun v ↦ ?_
          have hP : Continuous (fun t ↦ (parameter τ t : ℝ)) :=
            continuous_subtype_val.comp (parameter τ).continuous
          have hF : Continuous (fun t ↦
              (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights v.1) :=
            (StdSimplex.continuous_weights_apply ℝ v.1).comp
              ((orderedRealWeights V).continuous.comp
                ((toTop.map (ι.app (op U))).hom.continuous.comp f_σ.continuous))
          exact ((continuous_const.sub hP).mul hF).add (hP.mul (hTargetWeight_cont u σ v.1)) }
    have hbSide_map : ∀ t v, ((bSide t).map Subtype.val).weights v = sideWeight u σb τ t v := by
      intro t v
      rw [StdSimplex.weights_map, mapDomain_apply_eq_sum,
        Finsupp.sum_fintype _ _ (by intro _; simp only [ite_self])]
      by_cases hv : v ∈ Vside
      · change ∑ w : Vside, (if w.1 = v then sideWeight u σb τ t w.1 else 0) = _
        rw [Finset.sum_eq_single (⟨v, hv⟩ : Vside)]
        · simp
        · intro w _ hw; simp [show w.1 ≠ v from fun h ↦ hw (Subtype.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [hSideZero t v hv]
        apply Finset.sum_eq_zero; intro w _
        simp [show w.1 ≠ v from fun h ↦ hv (h ▸ w.2)]
    obtain ⟨ψ, hψ⟩ := exists_finiteTargetToReal ι W bSide (fun t ↦ by
      have hne : ((bSide t).weights.support.image Subtype.val).Nonempty := by
        by_contra hE
        rw [Finset.not_nonempty_iff_eq_empty, Finset.image_eq_empty] at hE
        have htot := (bSide t).total
        rw [Finsupp.sum, hE, Finset.sum_empty] at htot
        exact zero_ne_one htot
      refine hSupport_of_pos_g (hWU_of_u u) (t.map (stdSimplex.objEquiv σ).toOrderHom) hne ?_
      intro v hv y
      obtain ⟨w, hwSupp, rfl⟩ := Finset.mem_image.1 hv
      have hpos : 0 < sideWeight u σb τ t w.1 :=
        lt_of_le_of_ne ((bSide t).nonneg w) (Ne.symm (Finsupp.mem_support_iff.1 hwSupp))
      by_cases h1 : 0 < (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1
      · rw [hBoundaryWeights m σb ⟨y.1, hWU_of_u u y.2⟩ t]
        exact h1
      · have h1zero : (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1 = 0 :=
          le_antisymm (le_of_not_gt h1)
            ((orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).nonneg w.1)
        have h2pos : 0 < targetWeight u σ t w.1 := by
          by_contra h2le
          have h2zero : targetWeight u σ t w.1 = 0 :=
            le_antisymm (le_of_not_gt h2le) (hTargetWeight_nonneg u σ t w.1)
          have hsz : sideWeight u σb τ t w.1 = 0 := by
            dsimp only [sideWeight]
            change (1 - (parameter τ t : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U)) (f_σ t))).weights w.1 +
              (parameter τ t : ℝ) * targetWeight u σ t w.1 = 0
            rw [h1zero, h2zero]; ring
          linarith
        obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t w.1 h2pos
        have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
        exact hWpos (orderedSimplexEquiv m u j).1 ⟨w.1, hvj⟩
          (t.map (stdSimplex.objEquiv σ).toOrderHom) hjMem ⟨y.1, hW_le_sj y.2⟩)
    exact ⟨ψ, fun t v ↦ by rw [hψ t, hbSide_map]⟩
  let Ψ_side : presheafTensor (coveringNervePresheaf s) ((∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶
      F_sing :=
    { app W :=
        { app m := ↾fun p ↦
            (TopCat.toSSetObjEquiv |F.obj W| m).symm
              (Classical.choose (hSideExists W.unop m.unop p.1 p.2.1 p.2.2))
          naturality m m' θ := by
            rcases W with ⟨W⟩; rcases m with ⟨m⟩; rcases m' with ⟨m'⟩; rcases θ with ⟨θ⟩
            apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
            apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m')).injective
            ext t'
            apply injective_orderedRealWeights_comp (ι.app (op W))
            apply StdSimplex.weights_inj.1; ext v
            change (orderedRealWeights V (toTop.map (ι.app (op W))
                (Classical.choose (hSideExists W m' _ _ _) t'))).weights v =
              (orderedRealWeights V (toTop.map (ι.app (op W))
                (Classical.choose (hSideExists W m u σb τ)
                  (t'.map θ.toOrderHom)))).weights v
            rw [(Classical.choose_spec (hSideExists W m' _ _ _)) t' v,
              (Classical.choose_spec (hSideExists W m u σb τ)) _ v]
            dsimp only [sideWeight]
            have hP : parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' =
                parameter τ (t'.map θ.toOrderHom) := parameter_map θ τ t'
            have hF : TopCat.toSSetObjEquiv |F.obj (op U)| (op m')
                (f.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t' =
                TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
                  (t'.map θ.toOrderHom) := by
              rw [f.naturality_apply θ.op σb]; rfl
            have hI : (∂Δ[n]).ι.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb) =
                (Δ[n] : SSet.{u}).map θ.op ((∂Δ[n]).ι.app (op m) σb) :=
              (∂Δ[n]).ι.naturality_apply θ.op σb
            change (1 - (parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U))
                  (TopCat.toSSetObjEquiv |F.obj (op U)| (op m')
                    (f.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t'))).weights v +
              (parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' : ℝ) *
                targetWeight (((coveringNervePresheaf s).obj (op W)).map θ.op u)
                  ((∂Δ[n]).ι.app (op m') ((∂Δ[n] : SSet.{u}).map θ.op σb)) t' v =
              (1 - (parameter τ (t'.map θ.toOrderHom) : ℝ)) *
                (orderedRealWeights V (toTop.map (ι.app (op U))
                  (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb)
                    (t'.map θ.toOrderHom)))).weights v +
              (parameter τ (t'.map θ.toOrderHom) : ℝ) *
                targetWeight u ((∂Δ[n]).ι.app (op m) σb) (t'.map θ.toOrderHom) v
            rw [hP, hF, hI, hTargetWeight_map θ u ((∂Δ[n]).ι.app (op m) σb) t' v] }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
        apply (TopCat.toSSetObjEquiv |F.obj W₁| m).injective
        ext t
        apply injective_orderedRealWeights_comp (ι.app W₁)
        apply StdSimplex.weights_inj.1; ext v
        have hNat : toTop.map (F.map k) ≫ toTop.map (ι.app W₁) = toTop.map (ι.app W₂) := by
          rw [← toTop.map_comp, ι.naturality k]; exact congrArg toTop.map (Category.comp_id _)
        change (orderedRealWeights V (toTop.map (ι.app W₁)
            (Classical.choose (hSideExists W₁.unop m.unop _ σb τ) t))).weights v =
          (orderedRealWeights V ((toTop.map (F.map k) ≫ toTop.map (ι.app W₁))
            (Classical.choose (hSideExists W₂.unop m.unop u σb τ) t))).weights v
        rw [hNat, (Classical.choose_spec (hSideExists W₁.unop m.unop _ σb τ)) t v,
          (Classical.choose_spec (hSideExists W₂.unop m.unop u σb τ)) t v]
        rfl }
  -- Step 7: Construct `Ψ_G : presheafTensor (coveringNervePresheaf s) (Δ[n] ⊗ Δ[1]) ⟶ R_sing`
  -- using the universal straight-line homotopy `exists_straightHomotopy`.
  have hGExists : ∀ (W : B) (m : SimplexCategory)
      (u : ((coveringNervePresheaf s).obj (op W)).obj (op m))
      (σ : (Δ[n] : SSet.{u}).obj (op m))
      (τ : (Δ[1] : SSet.{u}).obj (op m)),
      ∃ h : RelativeSingularSimplex (RelativeRealization.obj F) W.1 m,
        ∀ (y : W.1) (t : StdSimplex ℝ (Fin (m.len + 1))) (v : V),
          (relWeights ι (h.val (y, t))).weights v =
            (1 - (parameter τ t : ℝ)) *
                (relWeights ι (g_s.val (⟨y.1, hWU_of_u u y.2⟩,
                  t.map (stdSimplex.objEquiv σ).toOrderHom))).weights v +
              (parameter τ t : ℝ) * targetWeight u σ t v := by
    intro W m u σ τ
    let P := StdSimplex ℝ (Fin (m.len + 1))
    have : CompactSpace P := StdSimplex.compactSpace ℝ (Fin (m.len + 1))
    have : T2Space P := (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m.len + 1))).t2Space
    have : LocallyCompactSpace P := inferInstance
    let C (v : Vu u) : Set P :=
      ⋃ j : Fin (m.len + 1),
        if hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1 then
          (fun t : P ↦ t.map (stdSimplex.objEquiv σ).toOrderHom) ⁻¹'
            tsupport (ρ (orderedSimplexEquiv m u j).1 ⟨v.1, hv⟩)
        else ∅
    have hCclosed : ∀ v : Vu u, IsClosed (C v) := fun v ↦
      isClosed_iUnion_of_finite fun j ↦ by
        by_cases hv : v.1 ∈ Vof (orderedSimplexEquiv m u j).1
        · simp only [hv, ↓reduceDIte]
          exact (isClosed_tsupport _).preimage
            (StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom)
        · simp only [hv, ↓reduceDIte]; exact isClosed_empty
    have hbC : ∀ (v : Vu u) (t : P), 0 < (bTarget u σ t).weights v → t ∈ C v := by
      intro v t hpos
      obtain ⟨j, hvj, hjMem⟩ := hTargetWeight_pos u σ t v.1 hpos
      refine Set.mem_iUnion.2 ⟨j, ?_⟩
      simp only [hvj, ↓reduceDIte]
      exact hjMem
    obtain ⟨H, hHbase, hHweights⟩ :=
      exists_straightHomotopy ι hInter2 (bTarget u σ) C hCclosed hbC
    have hInDom : ∀ q : W.1 × P,
        (g_s.val (⟨q.1.1, hWU_of_u u q.1.2⟩, q.2.map (stdSimplex.objEquiv σ).toOrderHom),
          (q.2, parameter τ q.2)) ∈ straightDomain ι C := by
      intro q v hv
      simp only [C, Set.mem_iUnion] at hv
      obtain ⟨j, hj⟩ := hv
      by_cases hvj : v.1 ∈ Vof (orderedSimplexEquiv m u j).1
      · simp only [hvj, ↓reduceDIte, Set.mem_preimage] at hj
        have hW_le_sj : W ≤ s (orderedSimplexEquiv m u j).1 := (orderedSimplexEquiv m u j).2
        exact hWpos (orderedSimplexEquiv m u j).1 ⟨v.1, hvj⟩
          (q.2.map (stdSimplex.objEquiv σ).toOrderHom) hj ⟨q.1.1, hW_le_sj q.1.2⟩
      · simp only [hvj, ↓reduceDIte] at hj
        exact False.elim hj
    let inDom : C(W.1 × P, straightDomain ι C) :=
      ⟨fun q ↦ ⟨(g_s.val (⟨q.1.1, hWU_of_u u q.1.2⟩, q.2.map (stdSimplex.objEquiv σ).toOrderHom),
          (q.2, parameter τ q.2)), hInDom q⟩,
        Continuous.subtype_mk
          ((g_s.val.continuous.comp
            (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
              ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv σ).toOrderHom).comp
                continuous_snd))).prodMk
            (continuous_snd.prodMk ((parameter τ).continuous.comp continuous_snd)))
          hInDom⟩
    let hSimp : RelativeSingularSimplex (RelativeRealization.obj F) W.1 m :=
      ⟨H.comp inDom, fun q ↦ (hHbase (inDom q)).trans (g_s.property _)⟩
    refine ⟨hSimp, fun y t v ↦ ?_⟩
    exact (hHweights (inDom (y, t)) v).trans (by rw [hbTarget_map]; rfl)
  let Ψ_G : presheafTensor (coveringNervePresheaf s) ((Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u})) ⟶
      R_sing :=
    { app W :=
        { app m := ↾fun p ↦ Classical.choose (hGExists W.unop m.unop p.1 p.2.1 p.2.2)
          naturality m m' θ := by
            rcases W with ⟨W⟩; rcases m with ⟨m⟩; rcases m' with ⟨m'⟩; rcases θ with ⟨θ⟩
            apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σ, τ⟩⟩
            apply Subtype.ext; ext ⟨y, t'⟩
            apply relSpace_ext ι hInter2
            · exact ((Classical.choose (hGExists W m' _ _ _)).property (y, t')).trans
                ((Classical.choose (hGExists W m u σ τ)).property
                  (y, t'.map θ.toOrderHom)).symm
            · apply StdSimplex.weights_inj.1; ext v
              change (relWeights ι ((Classical.choose
                  (hGExists W m' (((coveringNervePresheaf s).obj (op W)).map θ.op u)
                    ((Δ[n] : SSet.{u}).map θ.op σ) ((Δ[1] : SSet.{u}).map θ.op τ))).val (y, t'))).weights v =
                (relWeights ι ((Classical.choose (hGExists W m u σ τ)).val
                  (y, t'.map θ.toOrderHom))).weights v
              rw [(Classical.choose_spec (hGExists W m' _ _ _)) y t' v,
                (Classical.choose_spec (hGExists W m u σ τ)) y (t'.map θ.toOrderHom) v]
              have hP : parameter ((Δ[1] : SSet.{u}).map θ.op τ) t' =
                  parameter τ (t'.map θ.toOrderHom) := parameter_map θ τ t'
              have hMapσ : t'.map (stdSimplex.objEquiv ((Δ[n] : SSet.{u}).map θ.op σ)).toOrderHom =
                  (t'.map θ.toOrderHom).map (stdSimplex.objEquiv σ).toOrderHom := by
                rw [StdSimplex.map_map]; rfl
              rw [hP, hMapσ, hTargetWeight_map θ u σ t' v] }
      naturality W₂ W₁ k := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σ, τ⟩⟩
        apply Subtype.ext; ext ⟨y, t⟩
        apply relSpace_ext ι hInter2
        · exact ((Classical.choose (hGExists W₁.unop m.unop _ σ τ)).property (y, t)).trans
            ((Classical.choose (hGExists W₂.unop m.unop u σ τ)).property
              (⟨y.1, (leOfHom k.unop) y.2⟩, t)).symm
        · apply StdSimplex.weights_inj.1; ext v
          change (relWeights ι ((Classical.choose
              (hGExists W₁.unop m.unop (((coveringNervePresheaf s).map k).app m u) σ τ)).val
              (y, t))).weights v =
            (relWeights ι ((Classical.choose (hGExists W₂.unop m.unop u σ τ)).val
              (⟨y.1, (leOfHom k.unop) y.2⟩, t))).weights v
          rw [(Classical.choose_spec (hGExists W₁.unop m.unop _ σ τ)) y t v,
            (Classical.choose_spec (hGExists W₂.unop m.unop u σ τ)) ⟨y.1, (leOfHom k.unop) y.2⟩ t v]
          rfl }
  -- Step 8: Transport `Ψ_top`, `Ψ_side`, `Ψ_G` via `simplicialPresheafMappingHomEquiv`.
  let H_top : (Δ[n] : SSet.{u}) ⟶ A' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing Δ[n]).symm Ψ_top
  let H_side : (∂Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ A' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      ((∂Δ[n] : SSet.{u}) ⊗ Δ[1])).symm Ψ_side
  let G_cyl : (Δ[n] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ B' :=
    (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      ((Δ[n] : SSet.{u}) ⊗ Δ[1])).symm Ψ_G
  refine ⟨A', B', hKanA', hKanB', r₁, r₂, p', hSqComm, hr₁, hr₂, H_top, H_side, G_cyl,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) `SSet.ι₀ ≫ H_side = f ≫ r₁`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      (∂Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σb⟩
    rw [simplicialPresheafMappingHomEquiv_comp_coveringNerveRestriction hs F_sing f W m u σb]
    apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).injective
    ext t
    apply injective_orderedRealWeights_comp (ι.app (op W))
    apply StdSimplex.weights_inj.1; ext v
    have hNat : toTop.map (F.map (homOfLE (hWU_of_u u)).op) ≫ toTop.map (ι.app (op W)) =
        toTop.map (ι.app (op U)) := by
      rw [← toTop.map_comp, ι.naturality (homOfLE (hWU_of_u u)).op]
      exact congrArg toTop.map (Category.comp_id _)
    change (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hSideExists W m u σb (SSet.ι₀.app (op m) σb).2) t))).weights v =
      (orderedRealWeights V ((toTop.map (F.map (homOfLE (hWU_of_u u)).op) ≫
          toTop.map (ι.app (op W)))
        (TopCat.toSSetObjEquiv |F.obj (op U)| (op m) (f.app (op m) σb) t))).weights v
    rw [(Classical.choose_spec (hSideExists W m u σb _)) t v, hNat]
    dsimp only [sideWeight]
    rw [parameter_zero σb t]
    simp
  · -- (2) `SSet.ι₁ ≫ H_side = ∂Δ[n].ι ≫ H_top`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
      (∂Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, simplicialPresheafMappingHomEquiv_parameter,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σb⟩
    apply (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).injective
    ext t
    apply injective_orderedRealWeights_comp (ι.app (op W))
    apply StdSimplex.weights_inj.1; ext v
    change (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hSideExists W m u σb (SSet.ι₁.app (op m) σb).2) t))).weights v =
      (orderedRealWeights V (toTop.map (ι.app (op W))
        (Classical.choose (hTopExists W m u ((∂Δ[n]).ι.app (op m) σb)) t))).weights v
    rw [(Classical.choose_spec (hSideExists W m u σb _)) t v,
      (Classical.choose_spec (hTopExists W m u _)) t v]
    dsimp only [sideWeight]
    rw [parameter_one σb t]
    simp
  · -- (3) `SSet.ι₀ ≫ G_cyl = g ≫ r₂`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      (Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
    rw [simplicialPresheafMappingHomEquiv_comp_coveringNerveRestriction hs R_sing g W m u σ]
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u σ _)).property (y, t)).trans
        ((g.app (op m) σ).property (⟨y.1, hWU_of_u u y.2⟩, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose (hGExists W m u σ (SSet.ι₀.app (op m) σ).2)).val
          (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u σ _)) y t v]
      rw [parameter_zero σ t]
      have hgEq : g = SSet.yonedaEquiv.symm g_s := (SSet.yonedaEquiv.symm_apply_apply g).symm
      have hgApp : ((R_sing.map (homOfLE (hWU_of_u u)).op).app (op m) (g.app (op m) σ)).val (y, t) =
          g_s.val (⟨y.1, hWU_of_u u y.2⟩, t.map (stdSimplex.objEquiv σ).toOrderHom) := by
        rw [hgEq, SSet.yonedaEquiv_symm_app]; rfl
      rw [hgApp]; simp
  · -- (4) `SSet.ι₁ ≫ G_cyl = H_top ≫ p'`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      (Δ[n] : SSet.{u})).injective
    rw [simplicialPresheafMappingHomEquiv_parameter]
    change presheafTensorMapRight (coveringNervePresheaf s) SSet.ι₁ ≫
        simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
          ((Δ[n] : SSet.{u}) ⊗ Δ[1]) G_cyl =
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing (Δ[n] : SSet.{u}) H_top ≫ η
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, σ⟩
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u σ _)).property (y, t)).trans
        (((η.app (op W)).app (op m) _).property (y, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose (hGExists W m u σ (SSet.ι₁.app (op m) σ).2)).val
          (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u σ _)) y t v, parameter_one σ t]
      have hηw := (Classical.choose_spec (exists_realSectionToRel ι hInter2 W
        (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_top.app (op W)).app (op m) (u, σ))))).2 (y, t)
      change (1 - (1 : ℝ)) * _ + (1 : ℝ) * targetWeight u σ t v =
        (relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 W _)) (y, t))).weights v
      rw [hηw]
      have hEqTop : TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_top.app (op W)).app (op m) (u, σ)) t =
          Classical.choose (hTopExists W m u σ) t := by
        change TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).symm
            (Classical.choose (hTopExists W m u σ))) t = _
        rw [Equiv.apply_symm_apply]
      rw [hEqTop, (Classical.choose_spec (hTopExists W m u σ)) t v]
      ring
  · -- (5) `(∂Δ[n].ι ▷ Δ[1]) ≫ G_cyl = H_side ≫ p'`
    apply (simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
      ((∂Δ[n] : SSet.{u}) ⊗ Δ[1])).injective
    rw [simplicialPresheafMappingHomEquiv_parameter]
    change presheafTensorMapRight (coveringNervePresheaf s) ((∂Δ[n]).ι ▷ (Δ[1] : SSet.{u})) ≫
        simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) R_sing
          ((Δ[n] : SSet.{u}) ⊗ Δ[1]) G_cyl =
      simplicialPresheafMappingHomEquiv (coveringNervePresheaf s) F_sing
        ((∂Δ[n] : SSet.{u}) ⊗ Δ[1]) H_side ≫ η
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext; funext W; rcases W with ⟨W⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨u, ⟨σb, τ⟩⟩
    apply Subtype.ext; ext ⟨y, t⟩
    apply relSpace_ext ι hInter2
    · exact ((Classical.choose (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)).property (y, t)).trans
        (((η.app (op W)).app (op m) _).property (y, t)).symm
    · apply StdSimplex.weights_inj.1; ext v
      change (relWeights ι ((Classical.choose
          (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)).val (y, t))).weights v = _
      rw [(Classical.choose_spec (hGExists W m u ((∂Δ[n]).ι.app (op m) σb) τ)) y t v]
      have hηw := (Classical.choose_spec (exists_realSectionToRel ι hInter2 W
        (TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_side.app (op W)).app (op m) (u, (σb, τ)))))).2 (y, t)
      change _ =
        (relWeights ι ((Classical.choose (exists_realSectionToRel ι hInter2 W _)) (y, t))).weights v
      rw [hηw]
      have hEqSide : TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((Ψ_side.app (op W)).app (op m) (u, (σb, τ))) t =
          Classical.choose (hSideExists W m u σb τ) t := by
        change TopCat.toSSetObjEquiv |F.obj (op W)| (op m)
          ((TopCat.toSSetObjEquiv |F.obj (op W)| (op m)).symm
            (Classical.choose (hSideExists W m u σb τ))) t = _
        rw [Equiv.apply_symm_apply]
      rw [hEqSide, (Classical.choose_spec (hSideExists W m u σb τ)) t v,
        hBoundaryWeights m σb ⟨y.1, hWU_of_u u y.2⟩ t]

end ArbitrarySpaceCellular

/-! ### Section 4: Full arbitrary-space HTT Lemma 7.1.4.2 -/

section FullLemma7142

/-- **HTT Lemma 7.1.4.2 (arbitrary topological spaces)** ([April 9, 2017, printed p. 700 /
PDF p. 718](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=718)).
Let `X` be an arbitrary topological space (no Hausdorff, paracompactness, or topological-basis
assumptions) and let `B = paracompactOpens X` be the collection of open `F_σ` subsets of `X`.
Whenever `F : Bᵒᵖ ⥤ SSet.{u}` is projectively cofibrant and a homotopy sheaf on `B`, the
adjunction unit `F ⟶ Sing_X(|F|_X)` is a projective weak equivalence (objectwise weak homotopy
equivalence). -/
theorem isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ
    {X : TopCat.{u}}
    (F : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    [hCof : letI := kanQuillenModelCategory.{u}
      letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant F]
    (hSheaf : letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) F) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    WeakEquivalence ((relativeRealizationAdjunction X (paracompactOpens X)).unit.app F) := by
  classical
  let B := paracompactOpens X
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory B
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory Bᵒᵖ
  let := spacesOverBaseModelCategory X B
  let : SemilatticeInf B := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
  let : Bot B := ⟨⟨⊥, empty_mem_paracompactOpenBasis⟩⟩
  let : OrderBot B := ⟨fun W _ hx ↦ False.elim hx⟩
  have hInter2 : ∀ W₁ W₂ : B, W₁.1 ⊓ W₂.1 ∈ B := fun W₁ W₂ ↦
    inter_mem_paracompactOpenBasis W₁.2 W₂.2
  have hBotWC : IsWeaklyContractible (F.obj (op (⊥ : B))) :=
    isWeaklyContractible_bot_of_isHomotopySheaf (intersection_mem_paracompactOpens X)
      empty_mem_paracompactOpenBasis F hSheaf
  obtain ⟨M⟩ := exists_cellularOrderedSimplexModel F hBotWC
  have hCofM' : IsCofibrant M.F' := by
    rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
    unfold trivialFibrations
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    rw [show initial.to M.F' = initialIsInitial.to M.F' from initial.hom_ext _ _]
    have h := M.projectiveCofibrant initialIsInitial
    simpa only [projectiveCofibrations, projectiveFibrations, diagramWeakEquivalences,
      simplicialKanQuillenModel_fibrations, simplicialKanQuillenModel_weakEquivalences] using h
  let Q := CofibrantObject.HoCat.resolutionObj M.F''
  let pQ : Q ⟶ M.F'' := CofibrantObject.HoCat.pResolutionObj M.F''
  have hWeakToF' : WeakEquivalence M.toF' := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF' W)
  have hWeakToF : WeakEquivalence M.toF := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    exact (weakEquivalence_iff _).1 ((diagramWeakEquivalences_iff _).1 M.weakEquiv_toF W)
  let w₁ : Q ⟶ M.F' := pQ ≫ M.toF'
  let w₂ : Q ⟶ F := pQ ≫ M.toF
  have hw₁ : WeakEquivalence w₁ := inferInstance
  have hw₂ : WeakEquivalence w₂ := inferInstance
  have hSheafM' : IsSimplicialPresheafSheaf (basisOpensCover (B := B))
      (M.F' ⋙ SSet.toTop ⋙ TopCat.toSSet) := by
    rw [← isHomotopySheaf_iff_singReal]
    have hToF : ∀ W, simplicialGeometricWeakEquivalences (M.toF.app W) :=
      projectiveWeakEquivalence_app M.toF hWeakToF
    have hToF' : ∀ W, simplicialGeometricWeakEquivalences (M.toF'.app W) :=
      projectiveWeakEquivalence_app M.toF' hWeakToF'
    have hSheafM'' : IsHomotopySheaf (basisOpensCover (B := B)) M.F'' :=
      (isHomotopySheaf_iff_of_weakEquivalence _ M.toF hToF).2 hSheaf
    exact (isHomotopySheaf_iff_of_weakEquivalence _ M.toF' hToF').1 hSheafM''
  have hUnitM' : WeakEquivalence ((relativeRealizationAdjunction X B).unit.app M.F') := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rcases W with ⟨W⟩
    have hCell := simplicialGeometricWeakEquivalences_singRealToRelSing_cellular_openFσ
      M.ι M.hasSupport hSheafM' W
    have hFac := whiskerLeft_unit_comp_singRealToRelSing M.ι (paracompactOpens_inf_mem X)
    rw [← hFac]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_unit (M.F'.obj (op W))) hCell
  have hQAdj := relativeRealization_isQuillenAdjunction X B
  have hRealW₁ : WeakEquivalence ((relativeRealizationFunctor X B).map w₁) :=
    hQAdj.map_cofibrant_weakEquivalence w₁
  have hRealW₂ : WeakEquivalence ((relativeRealizationFunctor X B).map w₂) :=
    hQAdj.map_cofibrant_weakEquivalence w₂
  have hSingRealW₁ : WeakEquivalence
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
        ((relativeRealizationFunctor X B).map w₁)) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rw [enrichedUnderlying_relativeSingular_map_app]
    exact ((spacesOverBaseModelCategory_weakEquivalences X B).symm ▸
      (weakEquivalence_iff _).1 hRealW₁) W.unop
  have hSingRealW₂ : WeakEquivalence
      ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
        ((relativeRealizationFunctor X B).map w₂)) := by
    rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    intro W
    rw [enrichedUnderlying_relativeSingular_map_app]
    exact ((spacesOverBaseModelCategory_weakEquivalences X B).symm ▸
      (weakEquivalence_iff _).1 hRealW₂) W.unop
  have hNat₁ : w₁ ≫ (relativeRealizationAdjunction X B).unit.app M.F' =
      (relativeRealizationAdjunction X B).unit.app Q ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
          ((relativeRealizationFunctor X B).map w₁) :=
    (relativeRealizationAdjunction X B).unit.naturality w₁
  have hNat₂ : w₂ ≫ (relativeRealizationAdjunction X B).unit.app F =
      (relativeRealizationAdjunction X B).unit.app Q ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map
          ((relativeRealizationFunctor X B).map w₂) :=
    (relativeRealizationAdjunction X B).unit.naturality w₂
  have hUnitQ : WeakEquivalence ((relativeRealizationAdjunction X B).unit.app Q) :=
    (weakEquivalence_postcomp_iff ((relativeRealizationAdjunction X B).unit.app Q) _).1
      (by rw [← hNat₁]; infer_instance)
  exact (weakEquivalence_precomp_iff w₂ ((relativeRealizationAdjunction X B).unit.app F)).1
    (by rw [hNat₂]; infer_instance)

/-- **Arbitrary-space HTT Lemma 7.1.4.2** in the `RelativeSheafUnitWeakEquivalence` receiver
format (strengthening `RelativeSingularSheafification.relativeSheafUnitWeakEquivalence` by
dropping both `[T2Space X]` and `[ParacompactSpace X]`). -/
theorem relativeSheafUnitWeakEquivalence_of_topCat (X : TopCat.{u}) :
    RelativeSheafUnitWeakEquivalence X := by
  intro F hCof hFibr hSheaf
  let := spacesOverBaseEnrichedOrdinaryCategory X
  let := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let := kanQuillenModelCategory.{u}
  let := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  have hHSheaf : letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
      IsHomotopySheaf (basisOpensCover (B := paracompactOpens X)) F := by
    let := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
    exact ⟨F, 𝟙 F, (isProjectivelyFibrant_iff_kanValues F).1 hFibr,
      fun _ ↦ simplicialGeometricWeakEquivalences.id_mem _, hSheaf⟩
  have h := isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_openFσ F hHSheaf
  rw [weakEquivalence_iff, projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  exact h

end FullLemma7142

end

end HigherToposTheory.ParacompactSheafificationLocality
