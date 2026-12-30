module

public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Compactness.SigmaCompact

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.UrysohnsLemma

/-!
# Geometry of locally compact absolute neighborhood retracts

This module proves self-contained geometric properties of locally compact absolute neighborhood
retracts (`IsAbsoluteNeighborhoodRetract`) in the Book, with no external dependencies beyond
Mathlib:

1. **Compact-domain ANE property** (`exists_extension_of_isClosed_compact`): for every ANR `X`,
   every compact metrizable space `C`, every closed subset `A ⊆ C`, and every continuous map
   `F : C(A, X)`, there is an open neighborhood `W ⊆ C` of `A` and a continuous extension
   `G : C(W, X)`. The proof constructs a concave uniform-continuity modulus making `F`
   `1`-Lipschitz, equips the adjunction set `X ⊕ (C \ A)` with the quotient metric in which `X`
   is closed and isometric, and retracts a neighborhood of `X`.
2. **Local contractibility and local connectedness** (`exists_open_nhds_nullHomotopic`,
   `locallyPathConnectedSpace_of_anr`, `locallyConnectedSpace_of_anr`): for a locally compact ANR
   `X`, any compact subset `K ⊆ U` whose inclusion into an open neighborhood `U` is null-homotopic
   admits an open neighborhood `V` with `K ⊆ V ⊆ U` whose inclusion `V ↪ U` is null-homotopic in
   `U`. In particular, every locally compact ANR is locally path-connected and locally connected.
3. **Component separability** (`sigmaCompactSpace_of_connected_locallyCompact_metrizable`,
   `secondCountableTopology_of_connected_locallyCompact_metrizable`,
   `separableSpace_of_connected_locallyCompact_metrizable`,
   `separableSpace_of_isProperMap_sigmaCompact`): every connected locally compact metrizable space
   is `σ`-compact, second-countable, and separable; hence every connected component `C` of an open
   subset of a locally compact ANR is clopen and separable, and for any proper map `p : C(X, Y)`
   from a metrizable space `X`, `p ⁻¹' C` is also separable.
4. **Open subsets of locally compact ANRs are ANRs** (`exists_isClosedEmbedding_hilbertCube`,
   `exists_isClosedEmbedding_hilbertCubeProdReal`, `isAbsoluteNeighborhoodRetract_of_isOpen`):
   every locally compact `σ`-compact metrizable space admits a closed embedding into
   `ULift ((ℕ → I) × ℝ)` (which has the Tietze extension property). Applying this on each clopen
   connected component shows that every open subset of a locally compact ANR is itself an ANR.
-/

public section

open CategoryTheory TopologicalSpace Topology Filter Set
open scoped unitInterval Topology

universe u

namespace HigherToposTheory.CellLikeANRGeometry

noncomputable section

@[instance_reducible]
private def metricSpaceOfDist {α : Type u} (D : α → α → ℝ)
    (hself : ∀ x, D x x = 0) (hcomm : ∀ x y, D x y = D y x)
    (htri : ∀ x y z, D x z ≤ D x y + D y z) (heq : ∀ x y, D x y = 0 → x = y) :
    MetricSpace α :=
  letI : UniformSpace α := UniformSpace.ofDist D hself hcomm htri
  MetricSpace.ofDistTopology D hself hcomm htri
    (fun s ↦ by
      rw [isOpen_iff_mem_nhds]
      refine forall₂_congr fun x _ ↦ ?_
      rw [nhds_eq_comap_uniformity]
      exact ((UniformSpace.hasBasis_ofFun (exists_gt (0 : ℝ)) D hself hcomm htri
        (fun _ hε ↦ ⟨_ / 2, half_pos hε, fun _ hx _ hy ↦ by linarith⟩)).comap
          (Prod.mk x)).mem_iff)
    heq

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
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

private theorem isClosedEmbedding_of_isClosedMap {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf_closed : IsClosedMap f) (hf_cont : Continuous f)
    (hf_inj : Function.Injective f) : IsClosedEmbedding f := by
  refine ⟨⟨⟨le_antisymm (continuous_iff_le_induced.1 hf_cont) ?_⟩, hf_inj⟩,
    by simpa using hf_closed Set.univ isClosed_univ⟩
  intro U hU
  have hClosed : IsClosed (f '' Uᶜ) := hf_closed Uᶜ hU.isClosed_compl
  refine ⟨(f '' Uᶜ)ᶜ, hClosed.isOpen_compl, ?_⟩
  ext a
  constructor
  · intro ha
    by_contra haU
    exact ha ⟨a, haU, rfl⟩
  · rintro ha ⟨b, hb, hba⟩
    exact hb (hf_inj hba ▸ ha)

/-! ### 1. Concave modulus and compact-domain ANE property of ANRs -/

section CompactANE

private lemma min_one_div_add_le {s t d : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hd : 0 < d) :
    min 1 ((s + t) / d) ≤ min 1 (s / d) + min 1 (t / d) := by
  by_cases h1 : 1 ≤ s / d
  · have h2 : 0 ≤ min 1 (t / d) := le_min zero_le_one (div_nonneg ht hd.le)
    calc min 1 ((s + t) / d) ≤ 1 := min_le_left _ _
      _ = min 1 (s / d) := (min_eq_left h1).symm
      _ ≤ min 1 (s / d) + min 1 (t / d) := le_add_of_nonneg_right h2
  · by_cases h2 : 1 ≤ t / d
    · have h1' : 0 ≤ min 1 (s / d) := le_min zero_le_one (div_nonneg hs hd.le)
      calc min 1 ((s + t) / d) ≤ 1 := min_le_left _ _
        _ = min 1 (t / d) := (min_eq_left h2).symm
        _ ≤ min 1 (s / d) + min 1 (t / d) := le_add_of_nonneg_left h1'
    · push Not at h1 h2
      rw [min_eq_right h1.le, min_eq_right h2.le, ← add_div]
      exact min_le_right _ _

private lemma min_one_div_mono {s t d : ℝ} (hst : s ≤ t) (hd : 0 < d) :
    min 1 (s / d) ≤ min 1 (t / d) :=
  min_le_min le_rfl (div_le_div_of_nonneg_right hst hd.le)

private lemma exists_decreasing_modulus {C X : Type u} [MetricSpace C] [MetricSpace X]
    {A : Set C} (hA : IsCompact A) (F : C(A, X)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧ (∀ n, δ n ≤ 1 / ((n : ℝ) + 1)) ∧
      (∀ n (a₁ a₂ : A), dist a₁ a₂ < δ n → dist (F a₁) (F a₂) < (1 / 2 : ℝ) ^ (n + 1)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have huc := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous F.continuous)
  choose δ₀ hδ₀_pos hδ₀_uc using fun n : ℕ ↦ huc ((1 / 2 : ℝ) ^ (n + 1)) (by positivity)
  refine ⟨fun n ↦ min (δ₀ n) (1 / ((n : ℝ) + 1)), fun n ↦ lt_min (hδ₀_pos n) (by positivity),
    fun n ↦ min_le_right _ _, fun n a₁ a₂ h ↦ hδ₀_uc n (lt_of_lt_of_le h (min_le_left _ _))⟩

private theorem exists_lipschitz_modulus {C X : Type u} [MetricSpace C] [MetricSpace X]
    {A : Set C} (hA : IsCompact A) (F : C(A, X)) :
    ∃ φ : ℝ → ℝ,
      φ 0 = 0 ∧
      (∀ t, 0 ≤ t → t ≤ φ t) ∧
      (∀ s t, 0 ≤ s → s ≤ t → φ s ≤ φ t) ∧
      (∀ s t, 0 ≤ s → 0 ≤ t → φ (s + t) ≤ φ s + φ t) ∧
      (∀ ε > 0, ∃ η > 0, ∀ t, 0 ≤ t → t < η → φ t < ε) ∧
      (∀ a₁ a₂ : A, dist (F a₁) (F a₂) ≤ φ (dist a₁ a₂)) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hBdd : Bornology.IsBounded (Set.range F) := (isCompact_range F.continuous).isBounded
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 hBdd
  let D' : ℝ := max D 0
  have hD'_nonneg : 0 ≤ D' := le_max_right _ _
  have hD'_bound : ∀ a₁ a₂ : A, dist (F a₁) (F a₂) ≤ D' := fun a₁ a₂ ↦
    (hD ⟨a₁, rfl⟩ ⟨a₂, rfl⟩).trans (le_max_left _ _)
  obtain ⟨δ, hδ_pos, hδ_le, hδ_uc⟩ := exists_decreasing_modulus hA F
  let term : ℕ → ℝ → ℝ := fun n t ↦ (1 / 2 : ℝ) ^ (n + 1) * min 1 (t / δ (n + 1))
  have hGeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    simpa [pow_succ'] using (summable_geometric_two).mul_left (1 / 2 : ℝ)
  have hTerm_nonneg : ∀ n t, 0 ≤ t → 0 ≤ term n t := fun n t ht ↦
    mul_nonneg (by positivity) (le_min zero_le_one (div_nonneg ht (hδ_pos _).le))
  have hTerm_le : ∀ n t, 0 ≤ t → term n t ≤ (1 / 2 : ℝ) ^ (n + 1) := fun n t _ ↦
    mul_le_of_le_one_right (by positivity) (min_le_left _ _)
  have hSummable : ∀ t, 0 ≤ t → Summable (fun n ↦ term n t) := fun t ht ↦
    Summable.of_nonneg_of_le (fun n ↦ hTerm_nonneg n t ht) (fun n ↦ hTerm_le n t ht) hGeom
  let φ : ℝ → ℝ := fun t ↦ t + D' * min 1 (t / δ 0) + ∑' n : ℕ, term n t
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : ∀ n, term n 0 = 0 := fun n ↦ by simp [term, zero_div]
    simp [φ, h0, zero_div]
  · intro t ht
    have h1 : 0 ≤ D' * min 1 (t / δ 0) :=
      mul_nonneg hD'_nonneg (le_min zero_le_one (div_nonneg ht (hδ_pos 0).le))
    have h2 : 0 ≤ ∑' n, term n t := tsum_nonneg (fun n ↦ hTerm_nonneg n t ht)
    dsimp only [φ]
    linarith
  · intro s t hs hst
    have h1 : D' * min 1 (s / δ 0) ≤ D' * min 1 (t / δ 0) :=
      mul_le_mul_of_nonneg_left (min_one_div_mono hst (hδ_pos 0)) hD'_nonneg
    have h2 : ∑' n, term n s ≤ ∑' n, term n t :=
      (hSummable s hs).tsum_le_tsum
        (fun n ↦ mul_le_mul_of_nonneg_left (min_one_div_mono hst (hδ_pos _)) (by positivity))
        (hSummable t (hs.trans hst))
    dsimp only [φ]
    linarith
  · intro s t hs ht
    have h1 : D' * min 1 ((s + t) / δ 0) ≤ D' * min 1 (s / δ 0) + D' * min 1 (t / δ 0) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (min_one_div_add_le hs ht (hδ_pos 0)) hD'_nonneg
    have h2 : ∑' n, term n (s + t) ≤ (∑' n, term n s) + ∑' n, term n t := by
      rw [← (hSummable s hs).tsum_add (hSummable t ht)]
      refine (hSummable (s + t) (add_nonneg hs ht)).tsum_le_tsum (fun n ↦ ?_)
        ((hSummable s hs).add (hSummable t ht))
      dsimp only [term]
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (min_one_div_add_le hs ht (hδ_pos _)) (by positivity)
    dsimp only [φ]
    linarith
  · intro ε hε
    have hTailTend : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1)) atTop (𝓝 0) := by
      have hEq : (fun N : ℕ ↦ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1)) =
          (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N * ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) := by
        funext N
        rw [← tsum_mul_left]
        congr 1; funext n
        rw [← pow_add]; ring_nf
      rw [hEq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hTailTend (ε / 3) (by positivity)
    have hTail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) < ε / 3 := by
      have := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ by positivity)] at this
      exact this
    let P : ℝ → ℝ := fun t ↦ t + D' * min 1 (t / δ 0) + ∑ n ∈ Finset.range N, term n t
    have hP_cont : Continuous P := by
      refine (continuous_id.add (continuous_const.mul
        (continuous_const.min (continuous_id.div_const (δ 0))))).add ?_
      exact continuous_finset_sum_real _ _ fun n _ ↦
        continuous_const.mul (continuous_const.min (continuous_id.div_const (δ (n + 1))))
    have hP0 : P 0 = 0 := by simp [P, term, zero_div]
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hP_cont.continuousAt (ε / 3) (by positivity)
    refine ⟨η, hη_pos, fun t ht htη ↦ ?_⟩
    have hPt : P t < ε / 3 := by
      have h1 : dist t 0 < η := by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht]; exact htη
      have h2 := hη h1
      rw [hP0, Real.dist_eq, sub_zero] at h2
      exact (le_abs_self _).trans_lt h2
    have hSplit : ∑' n : ℕ, term n t =
        (∑ n ∈ Finset.range N, term n t) + ∑' n : ℕ, term (n + N) t :=
      ((hSummable t ht).sum_add_tsum_nat_add N).symm
    have hShiftInj : Function.Injective (fun n : ℕ ↦ n + N) :=
      fun _ _ h ↦ Nat.add_right_cancel h
    have hShiftSumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + N + 1)) :=
      hGeom.comp_injective hShiftInj
    have hShiftTermSumm : Summable (fun n : ℕ ↦ term (n + N) t) :=
      (hSummable t ht).comp_injective hShiftInj
    have hTailBound : ∑' n : ℕ, term (n + N) t ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + N + 1) :=
      hShiftTermSumm.tsum_le_tsum (fun n ↦ hTerm_le (n + N) t ht) hShiftSumm
    have hφ_eq : φ t = P t + ∑' n : ℕ, term (n + N) t := by
      dsimp only [φ, P]
      rw [hSplit]
      ring
    linarith
  · intro a₁ a₂
    by_cases h0 : dist a₁ a₂ = 0
    · have ha : a₁ = a₂ := eq_of_dist_eq_zero h0
      subst ha
      rw [dist_self, dist_self]
      have h0' : ∀ n, term n 0 = 0 := fun n ↦ by simp [term, zero_div]
      simp [φ, h0', zero_div]
    · have hd_pos : 0 < dist a₁ a₂ := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      by_cases hge : δ 0 ≤ dist a₁ a₂
      · have hmin : min 1 (dist a₁ a₂ / δ 0) = 1 :=
          min_eq_left ((one_le_div (hδ_pos 0)).2 hge)
        have hts : 0 ≤ ∑' n, term n (dist a₁ a₂) :=
          tsum_nonneg (fun n ↦ hTerm_nonneg n _ dist_nonneg)
        have h1 : D' ≤ φ (dist a₁ a₂) := by
          dsimp only [φ]
          rw [hmin, mul_one]
          linarith
        exact (hD'_bound a₁ a₂).trans h1
      · push Not at hge
        have hex : ∃ k : ℕ, δ k ≤ dist a₁ a₂ := by
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / dist a₁ a₂)
          refine ⟨k, (hδ_le k).trans ?_⟩
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          have hk1 : 1 / dist a₁ a₂ < (k : ℝ) + 1 := lt_trans hk (by linarith)
          rw [div_lt_iff₀ hd_pos] at hk1
          linarith
        classical
        let m := Nat.find hex
        have hm_spec : δ m ≤ dist a₁ a₂ := Nat.find_spec hex
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.1 hm0)
          rw [hm0'] at hm_spec
          linarith
        obtain ⟨n, hn⟩ : ∃ n, m = n + 1 :=
          Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm_pos)
        have hlt : dist a₁ a₂ < δ n :=
          lt_of_not_ge (Nat.find_min hex (show n < m by rw [hn]; exact Nat.lt_succ_self n))
        have hFlt : dist (F a₁) (F a₂) < (1 / 2 : ℝ) ^ (n + 1) := hδ_uc n a₁ a₂ hlt
        have hTermEq : term n (dist a₁ a₂) = (1 / 2 : ℝ) ^ (n + 1) := by
          dsimp only [term]
          rw [min_eq_left ((one_le_div (hδ_pos (n + 1))).2 (hn ▸ hm_spec)), mul_one]
        have hLeSum : term n (dist a₁ a₂) ≤ ∑' k, term k (dist a₁ a₂) :=
          (hSummable _ dist_nonneg).le_tsum n (fun k _ ↦ hTerm_nonneg k _ dist_nonneg)
        have h1 : 0 ≤ D' * min 1 (dist a₁ a₂ / δ 0) :=
          mul_nonneg hD'_nonneg (le_min zero_le_one (div_nonneg dist_nonneg (hδ_pos 0).le))
        dsimp only [φ]
        linarith

/-- Wrapper type for the metric adjunction space `X ⊕ (C \ A)` avoiding topology diamonds with
`instTopologicalSpaceSum`. -/
private structure AdjPoint (X C : Type u) (A : Set C) where
  val : X ⊕ {c : C // c ∉ A}

/-- **Compact-domain ANE property of ANRs.** Every continuous map `F : C(A, X)` from a closed
subset `A` of a compact metrizable space `C` into an absolute neighborhood retract `X` extends to
a continuous map on an open neighborhood `W` of `A` in `C`. -/
theorem exists_extension_of_isClosed_compact
    {X C : Type u} [TopologicalSpace X] [TopologicalSpace C] [MetrizableSpace C] [CompactSpace C]
    (hX : IsAbsoluteNeighborhoodRetract X) {A : Set C} (hA : IsClosed A) (F : C(A, X)) :
    ∃ W : Set C, IsOpen W ∧ A ⊆ W ∧
      ∃ G : C(W, X), ∀ (a : C) (ha : a ∈ A) (hw : a ∈ W), G ⟨a, hw⟩ = F ⟨a, ha⟩ := by
  by_cases hAne : A.Nonempty
  · have : Nonempty A := hAne.to_subtype
    have : MetrizableSpace X := hX.metrizableSpace
    let : MetricSpace X := metrizableSpaceMetric X
    let : MetricSpace C := metrizableSpaceMetric C
    obtain ⟨φ, hφ0, hφ_ge, hφ_mono, hφ_subadd, hφ_cont0, hφ_lip⟩ :=
      exists_lipschitz_modulus hA.isCompact F
    let ρ : C → C → ℝ := fun c₁ c₂ ↦ φ (dist c₁ c₂)
    have hρ_nonneg : ∀ c₁ c₂, 0 ≤ ρ c₁ c₂ := fun c₁ c₂ ↦
      dist_nonneg.trans (hφ_ge _ dist_nonneg)
    have hρ_self : ∀ c, ρ c c = 0 := fun c ↦ by simp [ρ, hφ0]
    have hρ_comm : ∀ c₁ c₂, ρ c₁ c₂ = ρ c₂ c₁ := fun c₁ c₂ ↦ by simp [ρ, dist_comm]
    have hρ_tri : ∀ c₁ c₂ c₃, ρ c₁ c₃ ≤ ρ c₁ c₂ + ρ c₂ c₃ := fun c₁ c₂ c₃ ↦
      (hφ_mono _ _ dist_nonneg (dist_triangle c₁ c₂ c₃)).trans
        (hφ_subadd _ _ dist_nonneg dist_nonneg)
    have hρ_ge : ∀ c₁ c₂, dist c₁ c₂ ≤ ρ c₁ c₂ := fun c₁ c₂ ↦ hφ_ge _ dist_nonneg
    have hGap : ∀ z : {c : C // c ∉ A}, ∃ r > 0, ∀ a : A, r ≤ ρ z.1 a.1 := by
      intro z
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z.1 z.2
      refine ⟨r, hr, fun a ↦ ?_⟩
      have hge : r ≤ dist z.1 a.1 := by
        by_contra hlt
        push Not at hlt
        exact hball (Metric.mem_ball'.2 hlt) a.2
      exact hge.trans (hρ_ge z.1 a.1)
    let M : Type u := AdjPoint X C A
    let D : M → M → ℝ := fun m₁ m₂ ↦
      match m₁.val, m₂.val with
      | Sum.inl x₁, Sum.inl x₂ => dist x₁ x₂
      | Sum.inl x, Sum.inr z => ⨅ a : A, (dist x (F a) + ρ a.1 z.1)
      | Sum.inr z, Sum.inl x => ⨅ a : A, (dist x (F a) + ρ a.1 z.1)
      | Sum.inr z₁, Sum.inr z₂ =>
        min (ρ z₁.1 z₂.1) (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1))
    have hBdd₁ : ∀ x z, BddBelow (Set.range fun a : A ↦ dist x (F a) + ρ a.1 z) :=
      fun _ _ ↦ ⟨0, by rintro _ ⟨a, rfl⟩; exact add_nonneg dist_nonneg (hρ_nonneg _ _)⟩
    have hBdd₂ : ∀ z₁ z₂, BddBelow
        (Set.range fun p : A × A ↦ ρ z₁ p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂) :=
      fun _ _ ↦ ⟨0, by rintro _ ⟨p, rfl⟩; exact add_nonneg (add_nonneg (hρ_nonneg _ _) dist_nonneg) (hρ_nonneg _ _)⟩
    have hD_self : ∀ m, D m m = 0 := by
      rintro ⟨x | z⟩
      · exact dist_self x
      · dsimp only [D]
        rw [hρ_self z.1, min_eq_left]
        exact le_ciInf fun p ↦ add_nonneg (add_nonneg (hρ_nonneg _ _) dist_nonneg) (hρ_nonneg _ _)
    have hD_comm : ∀ m₁ m₂, D m₁ m₂ = D m₂ m₁ := by
      rintro ⟨x₁ | z₁⟩ ⟨x₂ | z₂⟩
      · exact dist_comm x₁ x₂
      · rfl
      · rfl
      · dsimp only [D]
        rw [hρ_comm z₁.1 z₂.1]
        congr 1
        refine le_antisymm ?_ ?_
        · refine le_ciInf fun p ↦ ?_
          refine (ciInf_le (hBdd₂ z₁.1 z₂.1) (p.2, p.1)).trans_eq ?_
          rw [hρ_comm z₁.1 p.2.1, dist_comm (F p.2) (F p.1), hρ_comm p.1.1 z₂.1]
          ring
        · refine le_ciInf fun p ↦ ?_
          refine (ciInf_le (hBdd₂ z₂.1 z₁.1) (p.2, p.1)).trans_eq ?_
          rw [hρ_comm z₂.1 p.2.1, dist_comm (F p.2) (F p.1), hρ_comm p.1.1 z₁.1]
          ring
    have hD_tri : ∀ m₁ m₂ m₃, D m₁ m₃ ≤ D m₁ m₂ + D m₂ m₃ := by
      rintro ⟨x₁ | z₁⟩ ⟨x₂ | z₂⟩ ⟨x₃ | z₃⟩
      · exact dist_triangle x₁ x₂ x₃
      · dsimp only [D]
        have : ∀ a : A, (⨅ b : A, (dist x₁ (F b) + ρ b.1 z₃.1)) - dist x₁ x₂ ≤
            dist x₂ (F a) + ρ a.1 z₃.1 := fun a ↦ by
          have := ciInf_le (hBdd₁ x₁ z₃.1) a
          have := dist_triangle x₁ x₂ (F a)
          linarith
        linarith [le_ciInf this]
      · dsimp only [D]
        have h : ∀ a₁ a₂ : A, dist x₁ x₃ ≤
            (dist x₁ (F a₁) + ρ a₁.1 z₂.1) + (dist x₃ (F a₂) + ρ a₂.1 z₂.1) := by
          intro a₁ a₂
          have h1 := dist_triangle x₁ (F a₁) x₃
          have h2 := dist_triangle (F a₁) (F a₂) x₃
          have h3 : dist (F a₁) (F a₂) ≤ ρ a₁.1 a₂.1 := hφ_lip a₁ a₂
          have h4 := hρ_tri a₁.1 z₂.1 a₂.1
          rw [dist_comm (F a₂) x₃] at h2
          rw [hρ_comm z₂.1 a₂.1] at h4
          linarith
        have h' : ∀ a₁ : A, dist x₁ x₃ - (dist x₁ (F a₁) + ρ a₁.1 z₂.1) ≤
            ⨅ a₂ : A, (dist x₃ (F a₂) + ρ a₂.1 z₂.1) := fun a₁ ↦
          le_ciInf fun a₂ ↦ by linarith [h a₁ a₂]
        have h'' : dist x₁ x₃ - (⨅ a₂ : A, (dist x₃ (F a₂) + ρ a₂.1 z₂.1)) ≤
            ⨅ a₁ : A, (dist x₁ (F a₁) + ρ a₁.1 z₂.1) :=
          le_ciInf fun a₁ ↦ by linarith [h' a₁]
        linarith
      · dsimp only [D]
        have hle1 : (⨅ a : A, (dist x₁ (F a) + ρ a.1 z₃.1)) ≤
            (⨅ a : A, (dist x₁ (F a) + ρ a.1 z₂.1)) + ρ z₂.1 z₃.1 := by
          have : ∀ a : A, (⨅ b : A, (dist x₁ (F b) + ρ b.1 z₃.1)) - ρ z₂.1 z₃.1 ≤
              dist x₁ (F a) + ρ a.1 z₂.1 := fun a ↦ by
            have := ciInf_le (hBdd₁ x₁ z₃.1) a
            have := hρ_tri a.1 z₂.1 z₃.1
            linarith
          linarith [le_ciInf this]
        have hle2 : (⨅ a : A, (dist x₁ (F a) + ρ a.1 z₃.1)) ≤
            (⨅ a : A, (dist x₁ (F a) + ρ a.1 z₂.1)) +
              ⨅ p : A × A, (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1) := by
          have hpair : ∀ (a : A) (p : A × A),
              (⨅ b : A, (dist x₁ (F b) + ρ b.1 z₃.1)) ≤
                (dist x₁ (F a) + ρ a.1 z₂.1) + (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1) := by
            intro a p
            have h1 := ciInf_le (hBdd₁ x₁ z₃.1) p.2
            have h2 := dist_triangle x₁ (F a) (F p.2)
            have h3 := dist_triangle (F a) (F p.1) (F p.2)
            have h4 : dist (F a) (F p.1) ≤ ρ a.1 p.1.1 := hφ_lip a p.1
            have h5 := hρ_tri a.1 z₂.1 p.1.1
            linarith
          have h' : ∀ a : A, (⨅ b : A, (dist x₁ (F b) + ρ b.1 z₃.1)) - (dist x₁ (F a) + ρ a.1 z₂.1) ≤
              ⨅ p : A × A, (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1) := fun a ↦
            le_ciInf fun p ↦ by linarith [hpair a p]
          have h'' : (⨅ b : A, (dist x₁ (F b) + ρ b.1 z₃.1)) -
              (⨅ p : A × A, (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1)) ≤
              ⨅ a : A, (dist x₁ (F a) + ρ a.1 z₂.1) :=
            le_ciInf fun a ↦ by linarith [h' a]
          linarith
        rcases min_cases (ρ z₂.1 z₃.1) (⨅ p : A × A, (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1))
          with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
        · exact hle1
        · exact hle2
      · dsimp only [D]
        have : ∀ a : A, (⨅ b : A, (dist x₃ (F b) + ρ b.1 z₁.1)) - dist x₂ x₃ ≤
            dist x₂ (F a) + ρ a.1 z₁.1 := fun a ↦ by
          have h1 := ciInf_le (hBdd₁ x₃ z₁.1) a
          have h2 := dist_triangle x₃ x₂ (F a)
          rw [dist_comm x₃ x₂] at h2
          linarith
        linarith [le_ciInf this]
      · dsimp only [D]
        refine (min_le_right _ _).trans ?_
        have hpair : ∀ a₁ a₂ : A,
            (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1)) ≤
              (dist x₂ (F a₁) + ρ a₁.1 z₁.1) + (dist x₂ (F a₂) + ρ a₂.1 z₃.1) := by
          intro a₁ a₂
          have h1 := ciInf_le (hBdd₂ z₁.1 z₃.1) (a₁, a₂)
          have h2 := dist_triangle (F a₁) x₂ (F a₂)
          rw [dist_comm (F a₁) x₂] at h2
          rw [hρ_comm z₁.1 a₁.1] at h1
          linarith
        have h' : ∀ a₁ : A, (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1)) -
            (dist x₂ (F a₁) + ρ a₁.1 z₁.1) ≤ ⨅ a₂ : A, (dist x₂ (F a₂) + ρ a₂.1 z₃.1) := fun a₁ ↦
          le_ciInf fun a₂ ↦ by linarith [hpair a₁ a₂]
        have h'' : (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1)) -
            (⨅ a₂ : A, (dist x₂ (F a₂) + ρ a₂.1 z₃.1)) ≤ ⨅ a₁ : A, (dist x₂ (F a₁) + ρ a₁.1 z₁.1) :=
          le_ciInf fun a₁ ↦ by linarith [h' a₁]
        linarith
      · dsimp only [D]
        have hle1 : (⨅ a : A, (dist x₃ (F a) + ρ a.1 z₁.1)) ≤
            ρ z₁.1 z₂.1 + ⨅ a : A, (dist x₃ (F a) + ρ a.1 z₂.1) := by
          have : ∀ a : A, (⨅ b : A, (dist x₃ (F b) + ρ b.1 z₁.1)) - ρ z₁.1 z₂.1 ≤
              dist x₃ (F a) + ρ a.1 z₂.1 := fun a ↦ by
            have := ciInf_le (hBdd₁ x₃ z₁.1) a
            have := hρ_tri a.1 z₂.1 z₁.1
            rw [hρ_comm z₂.1 z₁.1] at this
            linarith
          linarith [le_ciInf this]
        have hle2 : (⨅ a : A, (dist x₃ (F a) + ρ a.1 z₁.1)) ≤
            (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1)) +
              ⨅ a : A, (dist x₃ (F a) + ρ a.1 z₂.1) := by
          have hpair : ∀ (p : A × A) (a : A),
              (⨅ b : A, (dist x₃ (F b) + ρ b.1 z₁.1)) ≤
                (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) + (dist x₃ (F a) + ρ a.1 z₂.1) := by
            intro p a
            have h1 := ciInf_le (hBdd₁ x₃ z₁.1) p.1
            have h2 := dist_triangle x₃ (F a) (F p.1)
            have h3 := dist_triangle (F a) (F p.2) (F p.1)
            have h4 : dist (F a) (F p.2) ≤ ρ a.1 p.2.1 := hφ_lip a p.2
            have h5 := hρ_tri a.1 z₂.1 p.2.1
            rw [dist_comm (F p.2) (F p.1)] at h3
            rw [hρ_comm z₂.1 p.2.1] at h5
            rw [hρ_comm p.1.1 z₁.1] at h1
            linarith
          have h' : ∀ p : A × A, (⨅ b : A, (dist x₃ (F b) + ρ b.1 z₁.1)) -
              (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) ≤
              ⨅ a : A, (dist x₃ (F a) + ρ a.1 z₂.1) := fun p ↦
            le_ciInf fun a ↦ by linarith [hpair p a]
          have h'' : (⨅ b : A, (dist x₃ (F b) + ρ b.1 z₁.1)) -
              (⨅ a : A, (dist x₃ (F a) + ρ a.1 z₂.1)) ≤
              ⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) :=
            le_ciInf fun p ↦ by linarith [h' p]
          linarith
        rcases min_cases (ρ z₁.1 z₂.1) (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1))
          with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rw [heq]
        · exact hle1
        · exact hle2
      · dsimp only [D]
        rcases min_cases (ρ z₁.1 z₂.1) (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1))
          with ⟨h12, _⟩ | ⟨h12, _⟩ <;>
        rcases min_cases (ρ z₂.1 z₃.1) (⨅ p : A × A, (ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1))
          with ⟨h23, _⟩ | ⟨h23, _⟩ <;> rw [h12, h23]
        · exact (min_le_left _ _).trans (hρ_tri z₁.1 z₂.1 z₃.1)
        · refine (min_le_right _ _).trans ?_
          have : ∀ p : A × A, (⨅ q : A × A, (ρ z₁.1 q.1.1 + dist (F q.1) (F q.2) + ρ q.2.1 z₃.1)) -
              ρ z₁.1 z₂.1 ≤ ρ z₂.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₃.1 := fun p ↦ by
            have := ciInf_le (hBdd₂ z₁.1 z₃.1) p
            have := hρ_tri z₁.1 z₂.1 p.1.1
            linarith
          linarith [le_ciInf this]
        · refine (min_le_right _ _).trans ?_
          have : ∀ p : A × A, (⨅ q : A × A, (ρ z₁.1 q.1.1 + dist (F q.1) (F q.2) + ρ q.2.1 z₃.1)) -
              ρ z₂.1 z₃.1 ≤ ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1 := fun p ↦ by
            have := ciInf_le (hBdd₂ z₁.1 z₃.1) p
            have := hρ_tri p.2.1 z₂.1 z₃.1
            linarith
          linarith [le_ciInf this]
        · refine (min_le_right _ _).trans ?_
          have hpair : ∀ p q : A × A,
              (⨅ r : A × A, (ρ z₁.1 r.1.1 + dist (F r.1) (F r.2) + ρ r.2.1 z₃.1)) ≤
                (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) +
                  (ρ z₂.1 q.1.1 + dist (F q.1) (F q.2) + ρ q.2.1 z₃.1) := by
            intro p q
            have h1 := ciInf_le (hBdd₂ z₁.1 z₃.1) (p.1, q.2)
            have h2 := dist_triangle (F p.1) (F p.2) (F q.2)
            have h3 := dist_triangle (F p.2) (F q.1) (F q.2)
            have h4 : dist (F p.2) (F q.1) ≤ ρ p.2.1 q.1.1 := hφ_lip p.2 q.1
            have h5 := hρ_tri p.2.1 z₂.1 q.1.1
            linarith
          have h' : ∀ p : A × A, (⨅ r : A × A, (ρ z₁.1 r.1.1 + dist (F r.1) (F r.2) + ρ r.2.1 z₃.1)) -
              (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) ≤
              ⨅ q : A × A, (ρ z₂.1 q.1.1 + dist (F q.1) (F q.2) + ρ q.2.1 z₃.1) := fun p ↦
            le_ciInf fun q ↦ by linarith [hpair p q]
          have h'' : (⨅ r : A × A, (ρ z₁.1 r.1.1 + dist (F r.1) (F r.2) + ρ r.2.1 z₃.1)) -
              (⨅ q : A × A, (ρ z₂.1 q.1.1 + dist (F q.1) (F q.2) + ρ q.2.1 z₃.1)) ≤
              ⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) :=
            le_ciInf fun p ↦ by linarith [h' p]
          linarith
    have hD_eq_zero : ∀ m₁ m₂, D m₁ m₂ = 0 → m₁ = m₂ := by
      rintro ⟨x₁ | z₁⟩ ⟨x₂ | z₂⟩ h
      · exact congrArg (fun x ↦ AdjPoint.mk (Sum.inl x)) (eq_of_dist_eq_zero h)
      · exfalso
        obtain ⟨r, hr, hgap⟩ := hGap z₂
        have hle : r ≤ D ⟨Sum.inl x₁⟩ ⟨Sum.inr z₂⟩ :=
          le_ciInf fun a ↦ by
            have := hgap a; rw [hρ_comm] at this
            linarith [dist_nonneg (x := x₁) (y := F a)]
        linarith
      · exfalso
        obtain ⟨r, hr, hgap⟩ := hGap z₁
        have hle : r ≤ D ⟨Sum.inr z₁⟩ ⟨Sum.inl x₂⟩ :=
          le_ciInf fun a ↦ by
            have := hgap a; rw [hρ_comm] at this
            linarith [dist_nonneg (x := x₂) (y := F a)]
        linarith
      · dsimp only [D] at h
        rcases min_cases (ρ z₁.1 z₂.1) (⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1))
          with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at h
          have hd0 : dist z₁.1 z₂.1 = 0 := le_antisymm ((hρ_ge z₁.1 z₂.1).trans h.le) dist_nonneg
          exact congrArg (fun z ↦ AdjPoint.mk (Sum.inr z)) (Subtype.ext (eq_of_dist_eq_zero hd0))
        · exfalso
          rw [heq] at h
          obtain ⟨r, hr, hgap⟩ := hGap z₁
          have hle : r ≤ ⨅ p : A × A, (ρ z₁.1 p.1.1 + dist (F p.1) (F p.2) + ρ p.2.1 z₂.1) :=
            le_ciInf fun p ↦ by
              have := hgap p.1
              have := hρ_nonneg p.2.1 z₂.1
              have := dist_nonneg (x := F p.1) (y := F p.2)
              linarith
          linarith
    let : MetricSpace M := metricSpaceOfDist D hD_self hD_comm hD_tri hD_eq_zero
    let inlM : X → M := fun x ↦ ⟨Sum.inl x⟩
    have hInlIso : Isometry inlM := Isometry.of_dist_eq fun _ _ ↦ rfl
    have hInlClosed : IsClosed (Set.range inlM) := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      rintro ⟨x | z⟩ hm
      · exact (hm ⟨x, rfl⟩).elim
      · obtain ⟨r, hr, hgap⟩ := hGap z
        refine ⟨r, hr, fun m hball ⟨x, hx⟩ ↦ ?_⟩
        subst hx
        have hlt : D ⟨Sum.inl x⟩ ⟨Sum.inr z⟩ < r := hball
        have hle : r ≤ D ⟨Sum.inl x⟩ ⟨Sum.inr z⟩ :=
          le_ciInf fun a ↦ by
            have := hgap a; rw [hρ_comm] at this
            linarith [dist_nonneg (x := x) (y := F a)]
        linarith
    have hInlEmb : IsClosedEmbedding inlM := ⟨hInlIso.isEmbedding, hInlClosed⟩
    obtain ⟨U, hU_open, hU_range, r, hr⟩ := hX.2 M inlM hInlEmb
    classical
    let q : C → M := fun c ↦ if hc : c ∈ A then ⟨Sum.inl (F ⟨c, hc⟩)⟩ else ⟨Sum.inr ⟨c, hc⟩⟩
    have hq_lip : ∀ c₁ c₂, dist (q c₁) (q c₂) ≤ ρ c₁ c₂ := by
      intro c₁ c₂
      change D (q c₁) (q c₂) ≤ ρ c₁ c₂
      dsimp only [q]
      split_ifs with h1 h2 h2
      · exact hφ_lip ⟨c₁, h1⟩ ⟨c₂, h2⟩
      · refine (ciInf_le (hBdd₁ (F ⟨c₁, h1⟩) c₂) ⟨c₁, h1⟩).trans_eq ?_
        simp
      · refine (ciInf_le (hBdd₁ (F ⟨c₂, h2⟩) c₁) ⟨c₂, h2⟩).trans_eq ?_
        simp [hρ_comm]
      · exact min_le_left _ _
    have hq_cont : Continuous q := by
      rw [Metric.continuous_iff]
      intro c ε hε
      obtain ⟨η, hη_pos, hη⟩ := hφ_cont0 ε hε
      refine ⟨η, hη_pos, fun c' hc' ↦ (hq_lip c' c).trans_lt (hη _ dist_nonneg hc')⟩
    refine ⟨q ⁻¹' U, hU_open.preimage hq_cont, fun a ha ↦ ?_,
      r.comp ⟨fun w ↦ ⟨q w.1, w.2⟩, (hq_cont.comp continuous_subtype_val).subtype_mk _⟩,
      fun a ha hw ↦ ?_⟩
    · have hqa : q a = inlM (F ⟨a, ha⟩) := dite_eq_left ha
      change q a ∈ U
      rw [hqa]
      exact hU_range ⟨F ⟨a, ha⟩, rfl⟩
    · have hqa : q a = inlM (F ⟨a, ha⟩) := dite_eq_left ha
      have hsub : (⟨q a, hw⟩ : U) = ⟨inlM (F ⟨a, ha⟩), hqa ▸ hw⟩ := Subtype.ext hqa
      change r ⟨q a, hw⟩ = F ⟨a, ha⟩
      rw [hsub]
      exact hr (F ⟨a, ha⟩) (hqa ▸ hw)
  · rw [Set.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    exact ⟨∅, isOpen_empty, Subset.rfl, ⟨fun x ↦ x.2.elim, continuous_of_discreteTopology⟩,
      fun _ ha _ ↦ ha.elim⟩

end CompactANE

/-! ### 2. Null-homotopy neighborhood extension and local connectedness of locally compact ANRs -/

section LocalContractibility

variable {X : Type u} [TopologicalSpace X]

/-- **Neighborhood upgrade of null-homotopy in a locally compact ANR.** Let `X` be a locally
compact ANR, let `K ⊆ U` be a compact subset of an open set `U ⊆ X`, and suppose the inclusion
`K ↪ U` is null-homotopic in `U`. Then there exists an open neighborhood `V` of `K` with
`K ⊆ V ⊆ U` such that the inclusion `V ↪ U` is null-homotopic in `U`. -/
theorem exists_open_nhds_nullHomotopic
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {u₀ : U}
    (hNull : (⟨fun k : K ↦ ⟨k.1, hKU k.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(K, U)).Homotopic (ContinuousMap.const K u₀)) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∃ hVU : V ⊆ U,
      (⟨fun v : V ↦ ⟨v.1, hVU v.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(V, U)).Homotopic (ContinuousMap.const V u₀) := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : T2Space X := hX.t2Space
  obtain ⟨H⟩ := hNull
  obtain ⟨L, hL_compact, hKL_int, hLU⟩ := exists_compact_between hK hU hKU
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL_compact
  have : MetrizableSpace L := IsEmbedding.subtypeVal.metrizableSpace
  let K_L : Set L := Subtype.val ⁻¹' K
  have hKL_closed : IsClosed K_L := hK.isClosed.preimage continuous_subtype_val
  have hKL_compact : IsCompact K_L := hKL_closed.isCompact
  let A₀ : Set (L × I) := Set.univ ×ˢ ({(0 : I)} : Set I)
  let A₁ : Set (L × I) := Set.univ ×ˢ ({(1 : I)} : Set I)
  let A₂ : Set (L × I) := K_L ×ˢ Set.univ
  have hA₀_closed : IsClosed A₀ := isClosed_univ.prod isClosed_singleton
  have hA₁_closed : IsClosed A₁ := isClosed_univ.prod isClosed_singleton
  have hA₂_closed : IsClosed A₂ := hKL_closed.prod isClosed_univ
  let A : Set (L × I) := (A₀ ∪ A₁) ∪ A₂
  have hA_closed : IsClosed A := (hA₀_closed.union hA₁_closed).union hA₂_closed
  classical
  let Ffun : L × I → X := fun p ↦
    if p.2 = 0 then p.1.1
    else if p.2 = 1 then u₀.1
    else if hk : p.1.1 ∈ K then (H (p.2, ⟨p.1.1, hk⟩)).1
    else p.1.1
  have hF_on_A₀ : Set.EqOn Ffun (fun p : L × I ↦ p.1.1) A₀ := by
    rintro ⟨l, t⟩ ⟨-, ht⟩
    have ht0 : t = 0 := ht
    simp [Ffun, ht0]
  have hF_on_A₁ : Set.EqOn Ffun (fun _ : L × I ↦ u₀.1) A₁ := by
    rintro ⟨l, t⟩ ⟨-, ht⟩
    have ht1 : t = 1 := ht
    simp [Ffun, ht1]
  have hF_on_A₂ : ∀ p : L × I, ∀ hp : p ∈ A₂, Ffun p = (H (p.2, ⟨p.1.1, hp.1⟩)).1 := by
    rintro ⟨l, t⟩ ⟨hl, -⟩
    dsimp only [Ffun]
    split_ifs with ht0 ht1 hk
    · subst ht0
      have h0 := H.apply_zero ⟨l.1, hl⟩
      exact (congrArg Subtype.val h0).symm
    · subst ht1
      have h1 := H.apply_one ⟨l.1, hl⟩
      exact (congrArg Subtype.val h1).symm
    · rfl
    · exact (hk hl).elim
  have hF_contA₀ : ContinuousOn Ffun A₀ :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.congr hF_on_A₀
  have hF_contA₁ : ContinuousOn Ffun A₁ :=
    continuous_const.continuousOn.congr hF_on_A₁
  have hF_contA₂ : ContinuousOn Ffun A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : A₂.domRestrict Ffun =
        fun q : A₂ ↦ (H (q.1.2, ⟨q.1.1.1, q.2.1⟩)).1 := by
      funext q
      exact hF_on_A₂ q.1 q.2
    rw [hEq]
    exact continuous_subtype_val.comp (H.continuous.comp
      ((continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _)))
  have hF_contA : ContinuousOn Ffun A :=
    (hF_contA₀.union_of_isClosed hF_contA₁ hA₀_closed hA₁_closed).union_of_isClosed
      hF_contA₂ (hA₀_closed.union hA₁_closed) hA₂_closed
  let F : C(A, X) := ⟨A.domRestrict Ffun, continuousOn_iff_continuous_domRestrict.1 hF_contA⟩
  obtain ⟨W, hW_open, hAW, G, hG⟩ := exists_extension_of_isClosed_compact hX hA_closed F
  let W' : Set (L × I) := {p | ∃ hp : p ∈ W, G ⟨p, hp⟩ ∈ U}
  have hW'_open : IsOpen W' := by
    have hEq : W' = Subtype.val '' (G ⁻¹' U) := by
      ext p
      constructor
      · rintro ⟨hp, hGU⟩
        exact ⟨⟨p, hp⟩, hGU, rfl⟩
      · rintro ⟨⟨q, hq⟩, hGU, rfl⟩
        exact ⟨hq, hGU⟩
    rw [hEq]
    exact hW_open.isOpenMap_subtype_val _ (hU.preimage G.continuous)
  have hTube : K_L ×ˢ (Set.univ : Set I) ⊆ W' := by
    rintro ⟨l, t⟩ ⟨hl, -⟩
    have hmemA : (l, t) ∈ A := Or.inr ⟨hl, trivial⟩
    refine ⟨hAW hmemA, ?_⟩
    rw [hG (l, t) hmemA (hAW hmemA)]
    change Ffun (l, t) ∈ U
    rw [hF_on_A₂ (l, t) ⟨hl, trivial⟩]
    exact (H (t, ⟨l.1, hl⟩)).2
  obtain ⟨V₀, T₀, hV₀_open, -, hKV₀, hT₀, hV₀T₀⟩ :=
    generalized_tube_lemma hKL_compact isCompact_univ hW'_open hTube
  obtain ⟨O, hO_open, hOV₀⟩ := isOpen_induced_iff.1 hV₀_open
  let V : Set X := interior L ∩ O
  have hV_open : IsOpen V := isOpen_interior.inter hO_open
  have hKV : K ⊆ V := fun k hk ↦ ⟨hKL_int hk, by
    have hkL : (⟨k, interior_subset (hKL_int hk)⟩ : L) ∈ V₀ := hKV₀ hk
    rwa [← hOV₀] at hkL⟩
  have hVU : V ⊆ U := fun v hv ↦ hLU (interior_subset hv.1)
  have hV_in_W' : ∀ (v : V) (t : I), ((⟨v.1, interior_subset v.2.1⟩ : L), t) ∈ W' := by
    intro v t
    have hv₀ : (⟨v.1, interior_subset v.2.1⟩ : L) ∈ V₀ := by
      rw [← hOV₀]; exact v.2.2
    exact hV₀T₀ ⟨hv₀, hT₀ trivial⟩
  refine ⟨V, hV_open, hKV, hVU, ⟨{
    toFun := fun p ↦ ⟨G ⟨(⟨p.2.1, interior_subset p.2.2.1⟩, p.1), (hV_in_W' p.2 p.1).1⟩,
      (hV_in_W' p.2 p.1).2⟩
    continuous_toFun := by
      refine (G.continuous.comp ?_).subtype_mk _
      exact (((continuous_subtype_val.comp continuous_snd).subtype_mk _).prodMk
        continuous_fst).subtype_mk _
    map_zero_left := fun v ↦ by
      apply Subtype.ext
      have hmemA : ((⟨v.1, interior_subset v.2.1⟩ : L), (0 : I)) ∈ A :=
        Or.inl (Or.inl ⟨trivial, rfl⟩)
      change G ⟨(⟨v.1, interior_subset v.2.1⟩, 0), _⟩ = v.1
      rw [hG _ hmemA _]
      exact hF_on_A₀ ⟨trivial, rfl⟩
    map_one_left := fun v ↦ by
      apply Subtype.ext
      have hmemA : ((⟨v.1, interior_subset v.2.1⟩ : L), (1 : I)) ∈ A :=
        Or.inl (Or.inr ⟨trivial, rfl⟩)
      change G ⟨(⟨v.1, interior_subset v.2.1⟩, 1), _⟩ = u₀.1
      rw [hG _ hmemA _]
      exact hF_on_A₁ ⟨trivial, rfl⟩ }⟩⟩

/-- **Local path-connectedness of locally compact ANRs.** Every locally compact absolute
neighborhood retract is locally path-connected. -/
theorem locallyPathConnectedSpace_of_anr
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X) :
    LocallyPathConnectedSpace X := by
  refine ⟨fun x ↦ ?_⟩
  rw [hasBasis_self]
  intro t ht
  obtain ⟨U, hUt, hU_open, hxU⟩ := mem_nhds_iff.1 ht
  have hNull : (⟨fun k : ({x} : Set X) ↦ ⟨k.1, Set.singleton_subset_iff.2 hxU k.2⟩,
      continuous_subtype_val.subtype_mk _⟩ : C(({x} : Set X), U)).Homotopic
      (ContinuousMap.const _ ⟨x, hxU⟩) := by
    have hEq : (⟨fun k : ({x} : Set X) ↦ ⟨k.1, Set.singleton_subset_iff.2 hxU k.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(({x} : Set X), U)) =
        ContinuousMap.const _ ⟨x, hxU⟩ := by
      ext ⟨y, hy⟩
      exact hy
    rw [hEq]
  obtain ⟨V, hV_open, hxV, hVU, ⟨H⟩⟩ := exists_open_nhds_nullHomotopic hX
    isCompact_singleton hU_open (Set.singleton_subset_iff.2 hxU) hNull
  have hV_sub_path : V ⊆ pathComponentIn U x := by
    intro v hv
    have hJoined : JoinedIn U v x := by
      refine ⟨{
        toFun := fun t ↦ (H (t, ⟨v, hv⟩)).1
        continuous_toFun := continuous_subtype_val.comp
          (H.continuous.comp (continuous_id.prodMk continuous_const))
        source' := congrArg Subtype.val (H.apply_zero ⟨v, hv⟩)
        target' := congrArg Subtype.val (H.apply_one ⟨v, hv⟩) },
        fun t ↦ (H (t, ⟨v, hv⟩)).2⟩
    exact hJoined.symm
  refine ⟨pathComponentIn U x, mem_of_superset (hV_open.mem_nhds (hxV rfl)) hV_sub_path,
    isPathConnected_pathComponentIn hxU, pathComponentIn_subset.trans hUt⟩

/-- **Local connectedness of locally compact ANRs.** Every locally compact absolute neighborhood
retract is locally connected. -/
theorem locallyConnectedSpace_of_anr
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X) :
    LocallyConnectedSpace X :=
  have := locallyPathConnectedSpace_of_anr hX
  inferInstance

end LocalContractibility

/-! ### 3. Component separability and σ-compactness -/

section ComponentSeparability

/-- Every connected, locally compact, metrizable space is `σ`-compact. -/
theorem sigmaCompactSpace_of_connected_locallyCompact_metrizable
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [LocallyCompactSpace Z]
    [ConnectedSpace Z] : SigmaCompactSpace Z := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  have : ParacompactSpace Z := inferInstance
  choose U hU_open hzU hU_comp using fun z : Z ↦ exists_isOpen_mem_isCompact_closure z
  obtain ⟨β, W, hW_open, hW_cover, hW_lf, hW_ref⟩ :=
    ParacompactSpace.locallyFinite_refinement Z U hU_open (Set.eq_univ_of_forall fun z ↦
      Set.mem_iUnion.2 ⟨z, hzU z⟩)
  have hW_comp : ∀ i : β, IsCompact (closure (W i)) := fun i ↦ by
    obtain ⟨z, hz⟩ := hW_ref i
    exact (hU_comp z).of_isClosed_subset isClosed_closure (closure_mono hz)
  have hCompact_fin : ∀ K : Set Z, IsCompact K → {i : β | (K ∩ W i).Nonempty}.Finite := by
    intro K hK
    have hLoc : ∀ x : K, ∃ O : Set Z, IsOpen O ∧ x.1 ∈ O ∧ {i : β | (O ∩ W i).Nonempty}.Finite := by
      intro x
      obtain ⟨O, hOx, hOfin⟩ := hW_lf x.1
      obtain ⟨O', hO'sub, hO'open, hxO'⟩ := mem_nhds_iff.1 hOx
      exact ⟨O', hO'open, hxO', hOfin.subset fun i ⟨y, hyO', hyW⟩ ↦ ⟨y, hyW, hO'sub hyO'⟩⟩
    choose O hO_open hxO hO_fin using hLoc
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover O hO_open fun x hx ↦
      Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
    have hSub : {i : β | (K ∩ W i).Nonempty} ⊆ ⋃ x ∈ F, {i : β | (O x ∩ W i).Nonempty} := by
      intro i ⟨y, hyK, hyW⟩
      obtain ⟨x, hxF, hyO⟩ := Set.mem_iUnion₂.1 (hF hyK)
      exact Set.mem_iUnion₂.2 ⟨x, hxF, y, hyO, hyW⟩
    exact (F.finite_toSet.biUnion fun x _ ↦ hO_fin x).subset hSub
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  let K : ℕ → Set Z := Nat.rec {z₀}
    (fun _ prev ↦ prev ∪ ⋃ i ∈ {i : β | (prev ∩ W i).Nonempty}, closure (W i))
  have hK_comp : ∀ n, IsCompact (K n) := by
    intro n
    induction n with
    | zero => exact isCompact_singleton
    | succ n ih =>
      exact ih.union ((hCompact_fin (K n) ih).isCompact_biUnion fun i _ ↦ hW_comp i)
  let S : Set Z := ⋃ n, K n
  have hS_W : ∀ i, (S ∩ W i).Nonempty → W i ⊆ S := by
    intro i ⟨y, hyS, hyW⟩
    obtain ⟨n, hyn⟩ := Set.mem_iUnion.1 hyS
    intro w hw
    exact Set.mem_iUnion.2 ⟨n + 1, Or.inr (Set.mem_iUnion₂.2 ⟨i, ⟨y, hyn, hyW⟩, subset_closure hw⟩)⟩
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro y hyS
    obtain ⟨i, hyW⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ y)
    exact ⟨W i, hS_W i ⟨y, hyS, hyW⟩, hW_open i, hyW⟩
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro y hyS
    obtain ⟨i, hyW⟩ := Set.mem_iUnion.1 (hW_cover.symm ▸ Set.mem_univ y)
    refine ⟨W i, fun w hw hwS ↦ hyS (hS_W i ⟨w, hwS, hw⟩ hyW), hW_open i, hyW⟩
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨z₀, Set.mem_iUnion.2 ⟨0, rfl⟩⟩
  exact ⟨⟨K, hK_comp, hS_univ⟩⟩

/-- Every connected, locally compact, metrizable space is second-countable. -/
theorem secondCountableTopology_of_connected_locallyCompact_metrizable
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [LocallyCompactSpace Z]
    [ConnectedSpace Z] : SecondCountableTopology Z := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  have : SigmaCompactSpace Z := sigmaCompactSpace_of_connected_locallyCompact_metrizable Z
  exact EMetric.secondCountable_of_sigmaCompact Z

/-- Every connected, locally compact, metrizable space is separable. -/
theorem separableSpace_of_connected_locallyCompact_metrizable
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [LocallyCompactSpace Z]
    [ConnectedSpace Z] : SeparableSpace Z :=
  have := secondCountableTopology_of_connected_locallyCompact_metrizable Z
  inferInstance

/-- The preimage of a `σ`-compact space under a proper map is `σ`-compact. -/
theorem sigmaCompactSpace_of_isProperMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [SigmaCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p) : SigmaCompactSpace X :=
  ⟨⟨fun n ↦ p ⁻¹' compactCovering Y n,
    fun n ↦ hp.isCompact_preimage (isCompact_compactCovering Y n),
    by rw [← Set.preimage_iUnion, iUnion_compactCovering, Set.preimage_univ]⟩⟩

/-- The preimage of a `σ`-compact space under a proper map from a metrizable space is separable. -/
theorem separableSpace_of_isProperMap_sigmaCompact {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [MetrizableSpace X] [SigmaCompactSpace Y] {p : C(X, Y)}
    (hp : IsProperMap p) : SeparableSpace X := by
  let : MetricSpace X := metrizableSpaceMetric X
  have : SigmaCompactSpace X := sigmaCompactSpace_of_isProperMap hp
  have : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  exact inferInstance

end ComponentSeparability

/-! ### 4. Closed embeddings into Hilbert cubes and open subsets of locally compact ANRs -/

section OpenSubsetsAreANR

private instance tietzeExtension_unitInterval : TietzeExtension.{u, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

private instance tietzeExtension_hilbertCubeProdReal :
    TietzeExtension.{u, u} (ULift.{u} ((ℕ → I) × ℝ)) :=
  TietzeExtension.of_homeo Homeomorph.ulift

/-- Every open subset of a metrizable Tietze extension space is an ANR. -/
theorem isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension
    {E : Type u} [TopologicalSpace E] [MetrizableSpace E] [TietzeExtension.{u, u} E]
    {O : Set E} (hO : IsOpen O) : IsAbsoluteNeighborhoodRetract O := by
  refine ⟨IsEmbedding.subtypeVal.metrizableSpace, fun M _ i hi ↦ ?_⟩
  let e := hi.isEmbedding.toHomeomorph
  let f : C(Set.range i, E) := (⟨Subtype.val, continuous_subtype_val⟩ : C(O, E)).comp e.symm
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hi.isClosed_range f
  have hgx : ∀ x : O, g (i x) = x.1 := fun x ↦ by
    have h := congrArg (fun φ : C(Set.range i, E) ↦ φ (e x)) hg
    have h1 : g (i x) = (e.symm (e x)).1 := h
    rw [e.symm_apply_apply] at h1
    exact h1
  refine ⟨g ⁻¹' O, hO.preimage g.continuous, ?_,
    ⟨fun w ↦ ⟨g w.1, w.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun x hx ↦ Subtype.ext (hgx x)⟩
  rintro _ ⟨x, rfl⟩
  change g (i x) ∈ O
  rw [hgx x]
  exact x.2

/-- Every retract of an open subset of a metrizable Tietze extension space is an ANR. -/
theorem isAbsoluteNeighborhoodRetract_of_retract_isOpen_tietzeExtension
    {X E : Type u} [TopologicalSpace X] [TopologicalSpace E] [MetrizableSpace E]
    [TietzeExtension.{u, u} E] {O : Set E} (hO : IsOpen O)
    (ι : C(X, O)) (r : C(O, X)) (hr : ∀ x, r (ι x) = x) :
    IsAbsoluteNeighborhoodRetract X := by
  have : MetrizableSpace O := IsEmbedding.subtypeVal.metrizableSpace
  have hEmb : IsEmbedding ι := by
    refine ⟨⟨?_⟩, Function.LeftInverse.injective hr⟩
    refine le_antisymm (continuous_iff_le_induced.1 ι.continuous) ?_
    intro s hs
    refine ⟨r ⁻¹' s, hs.preimage r.continuous, ?_⟩
    ext x; simp [hr x]
  refine ⟨hEmb.metrizableSpace, fun M _ i hi ↦ ?_⟩
  let e := hi.isEmbedding.toHomeomorph
  let f : C(Set.range i, E) := (⟨Subtype.val, continuous_subtype_val⟩ : C(O, E)).comp (ι.comp e.symm)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hi.isClosed_range f
  have hgx : ∀ x : X, g (i x) = (ι x).1 := fun x ↦ by
    have h := congrArg (fun φ : C(Set.range i, E) ↦ φ (e x)) hg
    have h1 : g (i x) = (ι (e.symm (e x))).1 := h
    rw [e.symm_apply_apply] at h1
    exact h1
  refine ⟨g ⁻¹' O, hO.preimage g.continuous, ?_,
    r.comp ⟨fun w ↦ ⟨g w.1, w.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun x hx ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    change g (i x) ∈ O
    rw [hgx x]
    exact (ι x).2
  · have hsub : (⟨g (i x), hx⟩ : O) = ι x := Subtype.ext (hgx x)
    change r ⟨g (i x), hx⟩ = x
    rw [hsub]
    exact hr x

/-- A homeomorphic copy of an ANR is an ANR. -/
theorem isAbsoluteNeighborhoodRetract_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (hY : IsAbsoluteNeighborhoodRetract Y) (e : X ≃ₜ Y) :
    IsAbsoluteNeighborhoodRetract X := by
  have : MetrizableSpace Y := hY.metrizableSpace
  refine ⟨e.isEmbedding.metrizableSpace, fun M _ i hi ↦ ?_⟩
  have hie : IsClosedEmbedding (i ∘ e.symm) := hi.comp e.symm.isClosedEmbedding
  obtain ⟨U, hU_open, hU_range, r, hr⟩ := hY.2 M (i ∘ e.symm) hie
  refine ⟨U, hU_open, ?_, (e.symm : C(Y, X)).comp r, fun x hx ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hU_range ⟨e x, by simp⟩
  · have h1 := hr (e x) (by simpa using hx)
    change e.symm (r ⟨i x, hx⟩) = x
    have hsub : (⟨i x, hx⟩ : U) = ⟨(i ∘ e.symm) (e x), by simpa using hx⟩ := by
      apply Subtype.ext; simp
    rw [hsub, h1, e.symm_apply_apply]

/-- Wrapper type for metric disjoint union `M ⊕ (X \ C)` avoiding topology diamonds with
`instTopologicalSpaceSum`. -/
private structure SumPoint (M X : Type u) (C : Set X) where
  val : M ⊕ {x : X // x ∉ C}

/-- Every clopen subset of an ANR is an ANR. -/
theorem isAbsoluteNeighborhoodRetract_of_isClopen {X : Type u} [TopologicalSpace X]
    (hX : IsAbsoluteNeighborhoodRetract X) {C : Set X} (hC : IsClopen C) :
    IsAbsoluteNeighborhoodRetract C := by
  have : MetrizableSpace X := hX.metrizableSpace
  let : MetricSpace X := metrizableSpaceMetric X
  refine ⟨IsEmbedding.subtypeVal.metrizableSpace, fun M _ i hi ↦ ?_⟩
  let M' : Type u := SumPoint M X C
  let D : M' → M' → ℝ := fun a b ↦
    match a.val, b.val with
    | Sum.inl m₁, Sum.inl m₂ => min 1 (dist m₁ m₂)
    | Sum.inr x₁, Sum.inr x₂ => min 1 (dist x₁.1 x₂.1)
    | Sum.inl _, Sum.inr _ => 2
    | Sum.inr _, Sum.inl _ => 2
  have hD_self : ∀ a, D a a = 0 := by
    rintro ⟨m | x⟩ <;> simp [D, dist_self]
  have hD_comm : ∀ a b, D a b = D b a := by
    rintro ⟨m₁ | x₁⟩ ⟨m₂ | x₂⟩ <;> simp [D, dist_comm]
  have hD_tri : ∀ a b c, D a c ≤ D a b + D b c := by
    have hmin_tri : ∀ {r₁ r₂ r₃ : ℝ}, 0 ≤ r₁ → 0 ≤ r₂ → r₃ ≤ r₁ + r₂ →
        min 1 r₃ ≤ min 1 r₁ + min 1 r₂ := by
      intro r₁ r₂ r₃ hr₁ hr₂ h
      by_cases h1 : 1 ≤ r₁
      · linarith [min_le_left 1 r₃, min_eq_left h1, le_min (zero_le_one (α := ℝ)) hr₂]
      · by_cases h2 : 1 ≤ r₂
        · linarith [min_le_left 1 r₃, min_eq_left h2, le_min (zero_le_one (α := ℝ)) hr₁]
        · push Not at h1 h2
          rw [min_eq_right h1.le, min_eq_right h2.le]
          exact (min_le_right 1 r₃).trans h
    rintro ⟨m₁ | x₁⟩ ⟨m₂ | x₂⟩ ⟨m₃ | x₃⟩
    · exact hmin_tri dist_nonneg dist_nonneg (dist_triangle m₁ m₂ m₃)
    · dsimp only [D]; linarith [le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := m₁) (y := m₂))]
    · dsimp only [D]; linarith [min_le_left (1 : ℝ) (dist m₁ m₃)]
    · dsimp only [D]; linarith [le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := x₂.1) (y := x₃.1))]
    · dsimp only [D]; linarith [le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := m₂) (y := m₃))]
    · dsimp only [D]; linarith [min_le_left (1 : ℝ) (dist x₁.1 x₃.1)]
    · dsimp only [D]; linarith [le_min (zero_le_one (α := ℝ)) (dist_nonneg (x := x₁.1) (y := x₂.1))]
    · exact hmin_tri dist_nonneg dist_nonneg (dist_triangle x₁.1 x₂.1 x₃.1)
  have hD_eq_zero : ∀ a b, D a b = 0 → a = b := by
    rintro ⟨m₁ | x₁⟩ ⟨m₂ | x₂⟩ h
    · dsimp only [D] at h
      rcases min_cases (1 : ℝ) (dist m₁ m₂) with ⟨h1, _⟩ | ⟨h2, _⟩
      · linarith
      · exact congrArg (fun m ↦ SumPoint.mk (Sum.inl m)) (eq_of_dist_eq_zero (h2 ▸ h))
    · dsimp only [D] at h; linarith
    · dsimp only [D] at h; linarith
    · dsimp only [D] at h
      rcases min_cases (1 : ℝ) (dist x₁.1 x₂.1) with ⟨h1, _⟩ | ⟨h2, _⟩
      · linarith
      · exact congrArg (fun x ↦ SumPoint.mk (Sum.inr x)) (Subtype.ext (eq_of_dist_eq_zero (h2 ▸ h)))
  let : MetricSpace M' := metricSpaceOfDist D hD_self hD_comm hD_tri hD_eq_zero
  let inlS : M → M' := fun m ↦ ⟨Sum.inl m⟩
  let inrS : {x : X // x ∉ C} → M' := fun x ↦ ⟨Sum.inr x⟩
  have hInl_inj : Function.Injective inlS := fun _ _ h ↦ Sum.inl.inj (congrArg SumPoint.val h)
  have hInr_inj : Function.Injective inrS := fun _ _ h ↦ Sum.inr.inj (congrArg SumPoint.val h)
  have hInl_cont : Continuous inlS := by
    rw [Metric.continuous_iff]
    intro m ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun m' hm' ↦ ?_⟩
    show min 1 (dist m' m) < ε
    exact (min_le_right 1 _).trans_lt (hm'.trans_le (min_le_right 1 ε))
  have hInr_cont : Continuous inrS := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨min 1 ε, lt_min zero_lt_one hε, fun x' hx' ↦ ?_⟩
    show min 1 (dist x'.1 x.1) < ε
    exact (min_le_right 1 _).trans_lt ((show dist x'.1 x.1 < min 1 ε from hx').trans_le (min_le_right 1 ε))
  have hInl_closedMap : IsClosedMap inlS := by
    intro F hF
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨m | x⟩ hm
    · have hmF : m ∉ F := fun h ↦ hm ⟨m, h, rfl⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl m hmF
      refine ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
      rintro ⟨m' | x'⟩ hlt ⟨a, haF, haeq⟩
      · have hma : a = m' := Sum.inl.inj (congrArg SumPoint.val haeq)
        subst hma
        have hdist : min 1 (dist a m) < min 1 r := hlt
        have hlt1 : min 1 (dist a m) < 1 := hdist.trans_le (min_le_left 1 r)
        have hd_lt : dist a m < r := by
          rcases min_cases (1 : ℝ) (dist a m) with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith
          · exact (h2 ▸ hdist).trans_le (min_le_right 1 r)
        exact hball hd_lt haF
      · exact nomatch congrArg SumPoint.val haeq
    · refine ⟨1, zero_lt_one, ?_⟩
      rintro ⟨m' | x'⟩ hlt ⟨a, _, haeq⟩
      · have : (2 : ℝ) < 1 := hlt
        linarith
      · exact nomatch congrArg SumPoint.val haeq
  have hInr_closedMap : IsClosedMap inrS := by
    intro F hF
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    rintro ⟨m | x⟩ hm
    · refine ⟨1, zero_lt_one, ?_⟩
      rintro ⟨m' | x'⟩ hlt ⟨a, _, haeq⟩
      · exact nomatch congrArg SumPoint.val haeq
      · have : (2 : ℝ) < 1 := hlt
        linarith
    · have hxF : x ∉ F := fun h ↦ hm ⟨x, h, rfl⟩
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl x hxF
      refine ⟨min 1 r, lt_min zero_lt_one hr, ?_⟩
      rintro ⟨m' | x'⟩ hlt ⟨a, haF, haeq⟩
      · exact nomatch congrArg SumPoint.val haeq
      · have hxa : a = x' := Sum.inr.inj (congrArg SumPoint.val haeq)
        subst hxa
        have hdist : min 1 (dist a.1 x.1) < min 1 r := hlt
        have hlt1 : min 1 (dist a.1 x.1) < 1 := hdist.trans_le (min_le_left 1 r)
        have hd_lt : dist a x < r := by
          rcases min_cases (1 : ℝ) (dist a.1 x.1) with ⟨h1, _⟩ | ⟨h2, _⟩
          · linarith
          · exact (h2 ▸ hdist).trans_le (min_le_right 1 r)
        exact hball hd_lt haF
  have hInl_emb : IsClosedEmbedding inlS := isClosedEmbedding_of_isClosedMap hInl_closedMap hInl_cont hInl_inj
  have hInr_emb : IsClosedEmbedding inrS := isClosedEmbedding_of_isClosedMap hInr_closedMap hInr_cont hInr_inj
  classical
  let j : X → M' := fun x ↦ if hx : x ∈ C then inlS (i ⟨x, hx⟩) else inrS ⟨x, hx⟩
  have hj_inj : Function.Injective j := by
    intro x₁ x₂ h
    dsimp only [j] at h
    split_ifs at h with h1 h2 h2
    · exact congrArg Subtype.val (hi.injective (hInl_inj h))
    · exact nomatch congrArg SumPoint.val h
    · exact nomatch congrArg SumPoint.val h
    · exact congrArg Subtype.val (hInr_inj h)
  have hj_cont : Continuous j := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x ∈ C
    · have hOn : ContinuousWithinAt j C x := by
        rw [continuousWithinAt_iff_continuousAt_domRestrict j hx]
        have hEq : C.domRestrict j = fun c : C ↦ inlS (i c) := by
          funext c; exact dite_eq_left c.2
        rw [hEq]
        exact (hInl_cont.comp hi.continuous).continuousAt
      exact hOn.continuousAt (hC.isOpen.mem_nhds hx)
    · have hOn : ContinuousWithinAt j Cᶜ x := by
        rw [continuousWithinAt_iff_continuousAt_domRestrict j hx]
        have hEq : Cᶜ.domRestrict j = fun c : {x : X // x ∉ C} ↦ inrS c := by
          funext c; exact dite_eq_right c.2
        rw [hEq]
        exact hInr_cont.continuousAt
      exact hOn.continuousAt (hC.isClosed.isOpen_compl.mem_nhds hx)
  have hj_closedMap : IsClosedMap j := by
    intro F hF
    have hEq : j '' F =
        ((inlS ∘ i) '' (Subtype.val ⁻¹' F : Set C)) ∪
        (inrS '' (Subtype.val ⁻¹' F : Set {x : X // x ∉ C})) := by
      ext m
      constructor
      · rintro ⟨x, hxF, rfl⟩
        by_cases hxC : x ∈ C
        · exact Or.inl ⟨⟨x, hxC⟩, hxF, (show j x = inlS (i ⟨x, hxC⟩) from dite_eq_left hxC).symm⟩
        · exact Or.inr ⟨⟨x, hxC⟩, hxF, (show j x = inrS ⟨x, hxC⟩ from dite_eq_right hxC).symm⟩
      · rintro (⟨⟨x, hxC⟩, hxF, rfl⟩ | ⟨⟨x, hxC⟩, hxF, rfl⟩)
        · exact ⟨x, hxF, show j x = inlS (i ⟨x, hxC⟩) from dite_eq_left hxC⟩
        · exact ⟨x, hxF, show j x = inrS ⟨x, hxC⟩ from dite_eq_right hxC⟩
    rw [hEq]
    exact ((hInl_emb.comp hi).isClosedMap _ (hF.preimage continuous_subtype_val)).union
      (hInr_emb.isClosedMap _ (hF.preimage continuous_subtype_val))
  have hj_emb : IsClosedEmbedding j := isClosedEmbedding_of_isClosedMap hj_closedMap hj_cont hj_inj
  obtain ⟨W', hW'_open, hW'_range, r', hr'⟩ := hX.2 M' j hj_emb
  let W : Set M := {m | ∃ hm : inlS m ∈ W', r' ⟨inlS m, hm⟩ ∈ C}
  have hW_open : IsOpen W := by
    let pW : Set M := inlS ⁻¹' W'
    have hpW_open : IsOpen pW := hW'_open.preimage hInl_cont
    let g : C(pW, X) := r'.comp ⟨fun w ↦ ⟨inlS w.1, w.2⟩,
      (hInl_cont.comp continuous_subtype_val).subtype_mk _⟩
    have hEq : W = Subtype.val '' (g ⁻¹' C) := by
      ext m
      constructor
      · rintro ⟨hm, hrm⟩
        exact ⟨⟨m, hm⟩, hrm, rfl⟩
      · rintro ⟨⟨m, hm⟩, hrm, rfl⟩
        exact ⟨hm, hrm⟩
    rw [hEq]
    exact hpW_open.isOpenMap_subtype_val _ (hC.isOpen.preimage g.continuous)
  have hW_range : Set.range i ⊆ W := by
    rintro _ ⟨c, rfl⟩
    have hjc : j c.1 = inlS (i c) := dite_eq_left c.2
    have hmem : inlS (i c) ∈ W' := hjc ▸ hW'_range ⟨c.1, rfl⟩
    refine ⟨hmem, ?_⟩
    have hsub : (⟨inlS (i c), hmem⟩ : W') = ⟨j c.1, hjc.symm ▸ hmem⟩ := Subtype.ext hjc.symm
    rw [hsub, hr' c.1 (hjc.symm ▸ hmem)]
    exact c.2
  refine ⟨W, hW_open, hW_range,
    ⟨fun w ↦ ⟨r' ⟨inlS w.1, w.2.1⟩, w.2.2⟩,
      (r'.continuous.comp ((hInl_cont.comp continuous_subtype_val).subtype_mk _)).subtype_mk _⟩,
    fun c hc ↦ ?_⟩
  apply Subtype.ext
  have hjc : j c.1 = inlS (i c) := dite_eq_left c.2
  have hsub : (⟨inlS (i c), hc.1⟩ : W') = ⟨j c.1, hjc.symm ▸ hc.1⟩ := Subtype.ext hjc.symm
  change r' ⟨inlS (i c), hc.1⟩ = c.1
  rw [hsub]
  exact hr' c.1 (hjc.symm ▸ hc.1)

/-- Every separable metrizable space admits a continuous injection into the Hilbert cube
`ℕ → I`. -/
theorem exists_continuous_injective_hilbertCube
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [SeparableSpace Z] :
    ∃ j₀ : C(Z, ℕ → I), Function.Injective j₀ := by
  by_cases hne : Nonempty Z
  · let : MetricSpace Z := metrizableSpaceMetric Z
    obtain ⟨a, ha_dense⟩ := TopologicalSpace.exists_dense_seq Z
    refine ⟨⟨fun z n ↦ Set.projIcc (0 : ℝ) 1 zero_le_one (dist z (a n)),
      continuous_pi fun n ↦ continuous_projIcc.comp (continuous_id.dist continuous_const)⟩, ?_⟩
    intro z₁ z₂ h
    by_contra hne'
    have hd_pos : 0 < dist z₁ z₂ := dist_pos.2 hne'
    let ε : ℝ := min 1 (dist z₁ z₂) / 2
    have hε_pos : 0 < ε := by positivity
    have hmem : (Metric.ball z₁ ε).Nonempty := ⟨z₁, Metric.mem_ball_self hε_pos⟩
    obtain ⟨w, hw_ball, ⟨n, rfl⟩⟩ :=
      ha_dense.inter_open_nonempty (Metric.ball z₁ ε) Metric.isOpen_ball hmem
    have h1 : dist z₁ (a n) < ε := by rw [dist_comm]; exact hw_ball
    have h1_lt1 : dist z₁ (a n) < 1 :=
      h1.trans_le (by dsimp only [ε]; linarith [min_le_left (1 : ℝ) (dist z₁ z₂)])
    have h2 : ε < dist z₂ (a n) := by
      have htri := dist_triangle z₁ (a n) z₂
      rw [dist_comm (a n) z₂] at htri
      have hε_le : ε ≤ dist z₁ z₂ / 2 :=
        by dsimp only [ε]; linarith [min_le_right (1 : ℝ) (dist z₁ z₂)]
      linarith
    have heq := congrArg (fun f : ℕ → I ↦ (f n : ℝ)) h
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (dist z₁ (a n)) : ℝ) =
      (Set.projIcc (0 : ℝ) 1 zero_le_one (dist z₂ (a n)) : ℝ) at heq
    rw [Set.coe_projIcc, Set.coe_projIcc,
      max_eq_right (le_min zero_le_one dist_nonneg),
      max_eq_right (le_min zero_le_one dist_nonneg),
      min_eq_right h1_lt1.le] at heq
    have hmin2 : ε < min 1 (dist z₂ (a n)) :=
      lt_min (by dsimp only [ε]; linarith [min_le_left (1 : ℝ) (dist z₁ z₂)]) h2
    linarith
  · rw [not_nonempty_iff] at hne
    exact ⟨⟨fun z ↦ (IsEmpty.false z).elim, continuous_of_discreteTopology⟩,
      Function.injective_of_subsingleton _⟩

/-- Every compact metrizable space admits a closed embedding into the lifted Hilbert cube
`ULift.{u} (ℕ → I)`. -/
theorem exists_isClosedEmbedding_hilbertCube
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [CompactSpace Z] :
    ∃ j : Z → ULift.{u} (ℕ → I), IsClosedEmbedding j := by
  let : MetricSpace Z := metrizableSpaceMetric Z
  have : SecondCountableTopology Z := EMetric.secondCountable_of_sigmaCompact Z
  have : SeparableSpace Z := inferInstance
  obtain ⟨j₀, hj₀_inj⟩ := exists_continuous_injective_hilbertCube Z
  let j : Z → ULift.{u} (ℕ → I) := fun z ↦ ULift.up (j₀ z)
  have hj_cont : Continuous j := continuous_uliftUp.comp j₀.continuous
  have hj_inj : Function.Injective j := fun _ _ h ↦ hj₀_inj (congrArg ULift.down h)
  exact ⟨j, hj_cont.isClosedEmbedding hj_inj⟩

/-- Every locally compact, `σ`-compact, metrizable space admits a closed embedding into
`ULift ((ℕ → I) × ℝ)`. -/
theorem exists_isClosedEmbedding_hilbertCubeProdReal
    (Z : Type u) [TopologicalSpace Z] [MetrizableSpace Z] [LocallyCompactSpace Z]
    [SigmaCompactSpace Z] :
    ∃ j : Z → ULift.{u} ((ℕ → I) × ℝ), IsClosedEmbedding j := by
  by_cases hne : Nonempty Z
  · let : MetricSpace Z := metrizableSpaceMetric Z
    have : SecondCountableTopology Z := EMetric.secondCountable_of_sigmaCompact Z
    have : SeparableSpace Z := inferInstance
    obtain ⟨j₀, hj₀_inj⟩ := exists_continuous_injective_hilbertCube Z
    have hStep : ∀ S : Set Z, IsCompact S → ∃ T : Set Z, IsCompact T ∧ S ⊆ interior T := fun S hS ↦ by
      obtain ⟨T, hT, hST, -⟩ := exists_compact_between hS isOpen_univ (subset_univ S)
      exact ⟨T, hT, hST⟩
    let nextK : {S : Set Z // IsCompact S} → ℕ → {T : Set Z // IsCompact T} := fun S n ↦
      let h := hStep (S.1 ∪ compactCovering Z (n + 1)) (S.2.union (isCompact_compactCovering Z (n + 1)))
      ⟨h.choose, h.choose_spec.1⟩
    let Kpair : ℕ → {S : Set Z // IsCompact S} :=
      Nat.rec ⟨compactCovering Z 0, isCompact_compactCovering Z 0⟩ (fun n prev ↦ nextK prev n)
    let K : ℕ → Set Z := fun n ↦ (Kpair n).1
    have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ (Kpair n).2
    have hK_step : ∀ n, K n ∪ compactCovering Z (n + 1) ⊆ interior (K (n + 1)) := fun n ↦
      (hStep ((Kpair n).1 ∪ compactCovering Z (n + 1))
        ((Kpair n).2.union (isCompact_compactCovering Z (n + 1)))).choose_spec.2
    have hK_mono : Monotone K := monotone_nat_of_le_succ fun n ↦
      Set.subset_union_left.trans ((hK_step n).trans interior_subset)
    have hK_cover : ∀ z : Z, ∃ m : ℕ, z ∈ interior (K m) := fun z ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (iUnion_compactCovering Z ▸ Set.mem_univ z)
      cases n with
      | zero => exact ⟨1, hK_step 0 (Or.inl hn)⟩
      | succ k => exact ⟨k + 1, hK_step k (Or.inr hn)⟩
    choose f hf0 hf1 hfIcc using fun n : ℕ ↦
      exists_continuous_zero_one_of_isClosed (hK_comp n).isClosed isOpen_interior.isClosed_compl
        (Set.disjoint_compl_right_iff_subset.2 (Set.subset_union_left.trans (hK_step n)))
    let ρ : Z → ℝ := fun z ↦ ∑' n : ℕ, f n z
    have hρ_fin : ∀ (m : ℕ) (z : Z), z ∈ interior (K m) → ρ z = ∑ n ∈ Finset.range m, f n z := by
      intro m z hz
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      exact hf0 n (hK_mono hn (interior_subset hz))
    have hρ_cont : Continuous ρ := by
      refine continuous_iff_continuousAt.2 fun z ↦ ?_
      obtain ⟨m, hm⟩ := hK_cover z
      have hEqOn : Set.EqOn ρ (fun w ↦ ∑ n ∈ Finset.range m, f n w) (interior (K m)) :=
        fun w hw ↦ hρ_fin m w hw
      have hContAt : ContinuousAt (fun w ↦ ∑ n ∈ Finset.range m, f n w) z :=
        (continuous_finset_sum_real _ _ fun n _ ↦ (f n).continuous).continuousAt
      exact hContAt.congr (Filter.eventuallyEq_of_mem (isOpen_interior.mem_nhds hm)
        fun w hw ↦ (hEqOn hw).symm)
    have hρ_bound : ∀ (m : ℕ) (z : Z), z ∉ K (m + 1) → (m : ℝ) ≤ ρ z := by
      intro m z hz
      obtain ⟨N, hN⟩ := hK_cover z
      have hmN : m ≤ N := by
        by_contra hlt
        push Not at hlt
        have hle : N ≤ m + 1 := Nat.le_succ_of_le hlt.le
        exact hz (hK_mono hle (interior_subset hN))
      rw [hρ_fin N z hN]
      have hSub : Finset.range m ⊆ Finset.range N := Finset.range_mono hmN
      have h1 : (∑ n ∈ Finset.range m, f n z) ≤ ∑ n ∈ Finset.range N, f n z :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun n _ _ ↦ (hfIcc n z).1
      have h2 : ∑ n ∈ Finset.range m, f n z = (m : ℝ) := by
        have hval : ∀ n ∈ Finset.range m, f n z = 1 := fun n hn ↦ by
          rw [Finset.mem_range] at hn
          refine hf1 n ?_
          intro hmem
          exact hz (hK_mono (Nat.succ_le_succ hn.le) (interior_subset hmem))
        rw [Finset.sum_congr rfl hval, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      linarith
    let j : Z → ULift.{u} ((ℕ → I) × ℝ) := fun z ↦ ULift.up (j₀ z, ρ z)
    have hj_cont : Continuous j :=
      continuous_uliftUp.comp (j₀.continuous.prodMk hρ_cont)
    have hj_inj : Function.Injective j := fun z₁ z₂ h ↦
      hj₀_inj (congrArg (fun p : ULift ((ℕ → I) × ℝ) ↦ p.down.1) h)
    have hj_proper : IsProperMap j := by
      rw [isProperMap_iff_isCompact_preimage]
      refine ⟨hj_cont, fun T hT ↦ ?_⟩
      have hT_real : IsCompact ((Prod.snd ∘ ULift.down) '' T) :=
        hT.image (continuous_snd.comp continuous_uliftDown)
      obtain ⟨B, hB⟩ := hT_real.isBounded.subset_closedBall (0 : ℝ)
      obtain ⟨m, hm⟩ := exists_nat_gt B
      have hSub : j ⁻¹' T ⊆ K (m + 1) := by
        intro z hz
        by_contra hnot
        have hm_le : (m : ℝ) ≤ ρ z := hρ_bound m z hnot
        have hmem : ρ z ∈ Metric.closedBall (0 : ℝ) B :=
          hB ⟨j z, hz, rfl⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        have : ρ z ≤ B := (le_abs_self _).trans hmem
        linarith
      exact (hK_comp (m + 1)).of_isClosed_subset (hT.isClosed.preimage hj_cont) hSub
    exact ⟨j, isClosedEmbedding_of_isClosedMap hj_proper.isClosedMap hj_cont hj_inj⟩
  · rw [not_nonempty_iff] at hne
    have hClosedMap : IsClosedMap (fun z : Z ↦ (IsEmpty.false z).elim : Z → ULift.{u} ((ℕ → I) × ℝ)) := by
      intro s _
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty
    exact ⟨fun z ↦ (IsEmpty.false z).elim,
      isClosedEmbedding_of_isClosedMap hClosedMap continuous_of_discreteTopology
        (Function.injective_of_subsingleton _)⟩

/-- A metrizable space partitioned into pairwise disjoint open ANR subsets is an ANR. -/
theorem isAbsoluteNeighborhoodRetract_of_clopen_partition {ι : Type*} {U : Type u}
    [TopologicalSpace U] [MetrizableSpace U] (V : ι → Set U) (hOpen : ∀ i, IsOpen (V i))
    (hDisj : Pairwise (fun i j ↦ Disjoint (V i) (V j))) (hCover : ⋃ i, V i = Set.univ)
    (hANR : ∀ i, IsAbsoluteNeighborhoodRetract (V i)) :
    IsAbsoluteNeighborhoodRetract U := by
  have hClosed : ∀ i, IsClosed (V i) := fun i ↦ by
    rw [← isOpen_compl_iff]
    have hEq : (V i)ᶜ = ⋃ j ∈ {j | j ≠ i}, V j := by
      ext u
      constructor
      · intro hu
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hCover.symm ▸ Set.mem_univ u)
        exact Set.mem_iUnion₂.2 ⟨j, fun h ↦ hu (h ▸ hj), hj⟩
      · intro hu hvi
        obtain ⟨j, hji, hvj⟩ := Set.mem_iUnion₂.1 hu
        exact (hDisj hji).le_bot ⟨hvj, hvi⟩
    rw [hEq]
    exact isOpen_biUnion fun j _ ↦ hOpen j
  refine ⟨inferInstance, fun M _ i hi ↦ ?_⟩
  classical
  have hPiece : ∀ k : ι, ∃ (O : Set M), IsOpen O ∧ i '' V k ⊆ O ∧
      ∃ r : C(O, U), ∀ (u : U) (hu : u ∈ V k) (hm : i u ∈ O), r ⟨i u, hm⟩ = u := by
    intro k
    have hEmb_k : IsClosedEmbedding (i ∘ (Subtype.val : V k → U)) :=
      hi.comp (hClosed k).isClosedEmbedding_subtypeVal
    obtain ⟨O, hO_open, hO_range, rk, hrk⟩ := (hANR k).2 M (i ∘ Subtype.val) hEmb_k
    refine ⟨O, hO_open, ?_, (⟨Subtype.val, continuous_subtype_val⟩ : C(V k, U)).comp rk,
      fun u hu hm ↦ ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact hO_range ⟨⟨u, hu⟩, rfl⟩
    · exact congrArg Subtype.val (hrk ⟨u, hu⟩ hm)
  choose O hO_open hO_sub r hr using hPiece
  let W : ι → Set M := fun k ↦
    if h1 : (V k).Nonempty then
      if h2 : (V k)ᶜ.Nonempty then
        {m : M | Metric.infDist m (i '' V k) < Metric.infDist m (i '' (V k)ᶜ)}
      else Set.univ
    else ∅
  have hW_open : ∀ k, IsOpen (W k) := fun k ↦ by
    dsimp only [W]
    split_ifs with h1 h2
    · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
    · exact isOpen_empty
  have hW_sub : ∀ k, i '' V k ⊆ W k := by
    intro k
    dsimp only [W]
    split_ifs with h1 h2
    · rintro _ ⟨u, hu, rfl⟩
      have h0 : Metric.infDist (i u) (i '' V k) = 0 :=
        Metric.infDist_zero_of_mem ⟨u, hu, rfl⟩
      have hClosedC : IsClosed (i '' (V k)ᶜ) := hi.isClosedMap _ (hOpen k).isClosed_compl
      have hNotMem : i u ∉ i '' (V k)ᶜ := by
        rintro ⟨v, hv, hvu⟩
        exact hv (hi.injective hvu ▸ hu)
      have hpos : 0 < Metric.infDist (i u) (i '' (V k)ᶜ) :=
        (hClosedC.notMem_iff_infDist_pos (h2.image i)).1 hNotMem
      show Metric.infDist (i u) (i '' V k) < Metric.infDist (i u) (i '' (V k)ᶜ)
      rw [h0]
      exact hpos
    · exact subset_univ _
    · rintro _ ⟨u, hu, rfl⟩
      exact (h1 ⟨u, hu⟩).elim
  have hW_disj : Pairwise (fun k l ↦ Disjoint (W k) (W l)) := by
    intro k l hkl
    rw [Set.disjoint_left]
    intro m hmk hml
    dsimp only [W] at hmk hml
    split_ifs at hmk with hk1 hk2 <;> try exact hmk
    · split_ifs at hml with hl1 hl2 <;> try exact hml
      · have hsub1 : i '' V l ⊆ i '' (V k)ᶜ :=
          Set.image_mono (Set.disjoint_left.1 (hDisj hkl.symm))
        have hsub2 : i '' V k ⊆ i '' (V l)ᶜ :=
          Set.image_mono (Set.disjoint_left.1 (hDisj hkl))
        have hle1 : Metric.infDist m (i '' (V k)ᶜ) ≤ Metric.infDist m (i '' V l) :=
          Metric.infDist_le_infDist_of_subset hsub1 (hl1.image i)
        have hle2 : Metric.infDist m (i '' (V l)ᶜ) ≤ Metric.infDist m (i '' V k) :=
          Metric.infDist_le_infDist_of_subset hsub2 (hk1.image i)
        have hlt1 : Metric.infDist m (i '' V k) < Metric.infDist m (i '' (V k)ᶜ) := hmk
        have hlt2 : Metric.infDist m (i '' V l) < Metric.infDist m (i '' (V l)ᶜ) := hml
        linarith
      · obtain ⟨u, hu⟩ := hk1
        exact hl2 ⟨u, Set.disjoint_left.1 (hDisj hkl) hu⟩
    · split_ifs at hml with hl1 hl2 <;> try exact hml
      · obtain ⟨u, hu⟩ := hl1
        exact hk2 ⟨u, Set.disjoint_left.1 (hDisj hkl.symm) hu⟩
      · obtain ⟨u, hu⟩ := hl1
        exact hk2 ⟨u, Set.disjoint_left.1 (hDisj hkl.symm) hu⟩
  let P : ι → Set M := fun k ↦ O k ∩ W k
  have hP_open : ∀ k, IsOpen (P k) := fun k ↦ (hO_open k).inter (hW_open k)
  have hP_disj : Pairwise (fun k l ↦ Disjoint (P k) (P l)) := fun k l hkl ↦
    (hW_disj hkl).mono Set.inter_subset_right Set.inter_subset_right
  let Ω : Set M := ⋃ k, P k
  have hΩ_open : IsOpen Ω := isOpen_iUnion hP_open
  have hΩ_range : Set.range i ⊆ Ω := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hCover.symm ▸ Set.mem_univ u)
    exact Set.mem_iUnion.2 ⟨k, hO_sub k ⟨u, hk, rfl⟩, hW_sub k ⟨u, hk, rfl⟩⟩
  have hIdx : ∀ w : Ω, ∃ k, w.1 ∈ P k := fun w ↦ Set.mem_iUnion.1 w.2
  choose idx hidx using hIdx
  have hIdxUnique : ∀ {k} {w : Ω}, w.1 ∈ P k → idx w = k := by
    intro k w hw
    by_contra hne
    exact (hP_disj hne).le_bot ⟨hidx w, hw⟩
  have hR_eq : ∀ {k l : ι} (hkl : k = l) {m : M} (hk : m ∈ O k) (hl : m ∈ O l),
      r k ⟨m, hk⟩ = r l ⟨m, hl⟩ := by
    rintro k _ rfl m hk hl; rfl
  let Rfun : Ω → U := fun w ↦ r (idx w) ⟨w.1, (hidx w).1⟩
  have hR_cont : Continuous Rfun := by
    refine continuous_iff_continuousAt.2 fun w ↦ ?_
    let S : Set Ω := Subtype.val ⁻¹' P (idx w)
    have hS_open : IsOpen S := (hP_open (idx w)).preimage continuous_subtype_val
    have hwS : w ∈ S := hidx w
    have hContAt : ContinuousWithinAt Rfun S w := by
      rw [continuousWithinAt_iff_continuousAt_domRestrict Rfun hwS]
      have hEq : S.domRestrict Rfun =
          fun z : S ↦ r (idx w) ⟨z.1.1, z.2.1⟩ := by
        funext z
        exact hR_eq (hIdxUnique z.2) (hidx z.1).1 z.2.1
      rw [hEq]
      exact ((r (idx w)).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).continuousAt
    exact hContAt.continuousAt (hS_open.mem_nhds hwS)
  refine ⟨Ω, hΩ_open, hΩ_range, ⟨Rfun, hR_cont⟩, fun u hu ↦ ?_⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (hCover.symm ▸ Set.mem_univ u)
  have hmemP : i u ∈ P k := ⟨hO_sub k ⟨u, hk, rfl⟩, hW_sub k ⟨u, hk, rfl⟩⟩
  have hidx_eq : idx ⟨i u, hu⟩ = k := hIdxUnique hmemP
  change r (idx ⟨i u, hu⟩) ⟨i u, (hidx ⟨i u, hu⟩).1⟩ = u
  rw [hR_eq hidx_eq (hidx ⟨i u, hu⟩).1 hmemP.1]
  exact hr k u hk hmemP.1

/-- **Open subsets of locally compact ANRs are ANRs.** Every open subset `U` of a locally compact
absolute neighborhood retract `X` is itself an absolute neighborhood retract. -/
theorem isAbsoluteNeighborhoodRetract_of_isOpen {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X) {U : Set X} (hU : IsOpen U) :
    IsAbsoluteNeighborhoodRetract U := by
  have : MetrizableSpace X := hX.metrizableSpace
  have : LocallyConnectedSpace X := locallyConnectedSpace_of_anr hX
  have : MetrizableSpace U := IsEmbedding.subtypeVal.metrizableSpace
  let compSet : ConnectedComponents X → Set X := fun c ↦ ConnectedComponents.mk ⁻¹' {c}
  have hCompEq : ∀ x : X, compSet (ConnectedComponents.mk x) = connectedComponent x := fun x ↦ by
    ext y
    change ConnectedComponents.mk y = ConnectedComponents.mk x ↔ y ∈ connectedComponent x
    rw [ConnectedComponents.coe_eq_coe, connectedComponent_eq_iff_mem]
  have hCompClopen : ∀ c : ConnectedComponents X, IsClopen (compSet c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hCompEq x]
    exact isClopen_connectedComponent
  have hCompConn : ∀ c : ConnectedComponents X, ConnectedSpace (compSet c) := fun c ↦ by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hCompEq x]
    exact Subtype.connectedSpace isConnected_connectedComponent
  let V : ConnectedComponents X → Set U := fun c ↦ Subtype.val ⁻¹' compSet c
  refine isAbsoluteNeighborhoodRetract_of_clopen_partition V
    (fun c ↦ (hCompClopen c).isOpen.preimage continuous_subtype_val)
    (fun c₁ c₂ hne ↦ Set.disjoint_left.2 fun u h1 h2 ↦
      hne (Eq.trans (Set.mem_singleton_iff.1 h1).symm (Set.mem_singleton_iff.1 h2)))
    (by ext u; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.2 ⟨ConnectedComponents.mk u.1, rfl⟩⟩)
    (fun c ↦ ?_)
  have : ConnectedSpace (compSet c) := hCompConn c
  have : LocallyCompactSpace (compSet c) := (hCompClopen c).isClosed.locallyCompactSpace
  have : MetrizableSpace (compSet c) := IsEmbedding.subtypeVal.metrizableSpace
  have : SigmaCompactSpace (compSet c) :=
    sigmaCompactSpace_of_connected_locallyCompact_metrizable (compSet c)
  have hCompANR : IsAbsoluteNeighborhoodRetract (compSet c) :=
    isAbsoluteNeighborhoodRetract_of_isClopen hX (hCompClopen c)
  let E : Type u := ULift.{u} ((ℕ → I) × ℝ)
  have : MetrizableSpace E := Homeomorph.ulift.isEmbedding.metrizableSpace
  let : MetricSpace E := metrizableSpaceMetric E
  obtain ⟨j, hj⟩ := exists_isClosedEmbedding_hilbertCubeProdReal (compSet c)
  obtain ⟨O, hO_open, hO_range, r, hr⟩ := hCompANR.2 E j hj
  let Uc : Set (compSet c) := Subtype.val ⁻¹' U
  have hUc_open : IsOpen Uc := hU.preimage continuous_subtype_val
  let O' : Set E := {e | ∃ he : e ∈ O, r ⟨e, he⟩ ∈ Uc}
  have hO'_open : IsOpen O' := by
    have hEq : O' = Subtype.val '' (r ⁻¹' Uc) := by
      ext e
      constructor
      · rintro ⟨he, hre⟩; exact ⟨⟨e, he⟩, hre, rfl⟩
      · rintro ⟨⟨e, he⟩, hre, rfl⟩; exact ⟨he, hre⟩
    rw [hEq]
    exact hO_open.isOpenMap_subtype_val _ (hUc_open.preimage r.continuous)
  have hjO' : ∀ x : Uc, j x.1 ∈ O' := fun x ↦ by
    have hmem : j x.1 ∈ O := hO_range ⟨x.1, rfl⟩
    refine ⟨hmem, ?_⟩
    rw [hr x.1 hmem]
    exact x.2
  have hUc_ANR : IsAbsoluteNeighborhoodRetract Uc :=
    isAbsoluteNeighborhoodRetract_of_retract_isOpen_tietzeExtension hO'_open
      ⟨fun x ↦ ⟨j x.1, hjO' x⟩, (hj.continuous.comp continuous_subtype_val).subtype_mk _⟩
      ⟨fun e ↦ ⟨r ⟨e.1, e.2.1⟩, e.2.2⟩,
        (r.continuous.comp ((continuous_subtype_val.subtype_mk _))).subtype_mk _⟩
      (fun x ↦ Subtype.ext (hr x.1 (hjO' x).1))
  let eHomeo : V c ≃ₜ Uc :=
    { toFun := fun v ↦ ⟨⟨v.1.1, v.2⟩, v.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isAbsoluteNeighborhoodRetract_of_homeomorph hUc_ANR eHomeo

end OpenSubsetsAreANR

end

end HigherToposTheory.CellLikeANRGeometry
