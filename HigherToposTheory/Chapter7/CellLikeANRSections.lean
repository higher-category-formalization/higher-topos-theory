module

public import HigherToposTheory.Chapter7.CellLikeANRMaps
public import HigherToposTheory.Chapter7.FineHomotopySections
public import HigherToposTheory.Chapter7.LocallyFiniteSimplicialComplexes

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ShrinkingLemma

/-!
# Sections equivalences for proper maps of locally compact ANRs

This module proves the `(2) ⇒ (1)` input `HomotopyEquivalenceSectionsEquivalence` of
[HTT Proposition 7.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=800):
for any proper map `p : X ⟶ Y` of locally compact absolute neighborhood retracts (ANRs) such that
`p.restrictPreimage U : p⁻¹ U ⟶ U` is a homotopy equivalence for every open subset `U ⊆ Y`, the
unit `F ⟶ p_* p^* F` is an equivalence on sections over every open `U ⊆ Y` for every sheaf
`F ∈ Shv(ULift Y)`.

The proof combines:
1. Embedding any locally compact ANR `X : Type u` as a neighborhood retract of a real normed space
   `E : Type u` (`lp (fun _ : X ↦ ℝ) ∞`, with no separability hypothesis), inherited immediately
   by every open subset (`isNormedNeighborhoodRetract_of_locallyCompact_anr`,
   `IsNormedNeighborhoodRetract.openSubset`).
2. Locally finite simplicial complex domination for locally compact neighborhood retracts of
   normed spaces (`exists_locallyFiniteComplex_domination`).
3. Relative lifting for locally finite complexes of arbitrary (possibly unbounded) local dimension
   via barycentric subdivision, radial coning, and even-odd graph-distance shells
   (`exists_locallyFiniteComplex_relativeLift`), proving Haver's criterion
   (`isFineHomotopyEquivalence_of_restrictsToHomotopyEquivalences`).
4. Assembling with `FineHomotopySections.homotopyEquivalenceSectionsEquivalence_of_fineHomotopyEquivalence`
   (which uses mounted HTT Corollary 7.1.4.4 and Proposition 7.1.5.1) to prove
   `homotopyEquivalenceSectionsEquivalence : HomotopyEquivalenceSectionsEquivalence.{u}`.
-/

public section

open Set Topology Filter TopologicalSpace
open HigherToposTheory.FineHomotopySections
open HigherToposTheory.LocallyFiniteSimplicialComplexes
open HigherToposTheory.LocallyFiniteSimplicialComplexes.Realization
open scoped Classical unitInterval BigOperators

universe u

namespace HigherToposTheory.CellLikeANRSections

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Normed neighborhood retracts and embedding of locally compact ANRs -/

/-- A topological space `X : Type u` is a **normed neighborhood retract** if it embeds into a real
normed space `E : Type u` and is a retract of an open neighborhood `Ω ⊆ E` of its image. -/
@[expose] def IsNormedNeighborhoodRetract (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (i : X → E),
    IsEmbedding i ∧ ∃ (Ω : Set E), IsOpen Ω ∧ Set.range i ⊆ Ω ∧
      ∃ r : C(Ω, X), ∀ x (hx : i x ∈ Ω), r ⟨i x, hx⟩ = x

theorem IsNormedNeighborhoodRetract.metrizableSpace {X : Type u} [TopologicalSpace X]
    (hX : IsNormedNeighborhoodRetract X) : MetrizableSpace X := by
  obtain ⟨E, _, _, i, hi, _⟩ := hX
  exact hi.metrizableSpace

theorem IsNormedNeighborhoodRetract.openSubset {X : Type u} [TopologicalSpace X]
    (hX : IsNormedNeighborhoodRetract X) (U : Opens X) :
    IsNormedNeighborhoodRetract U := by
  obtain ⟨E, hN, hS, i, hi, Ω, hΩopen, hΩsub, r, hr⟩ := hX
  let ΩU : Set E := Subtype.val '' (r ⁻¹' (U : Set X))
  have hΩU_open : IsOpen ΩU :=
    hΩopen.isOpenMap_subtype_val _ (U.isOpen.preimage r.continuous)
  have hΩU_sub : Set.range (i ∘ Subtype.val : U → E) ⊆ ΩU := by
    rintro e ⟨⟨x, hxU⟩, rfl⟩
    refine ⟨⟨i x, hΩsub ⟨x, rfl⟩⟩, ?_, rfl⟩
    change r ⟨i x, hΩsub ⟨x, rfl⟩⟩ ∈ (U : Set X)
    rw [hr x _]; exact hxU
  have hΩU_mem : ∀ e ∈ ΩU, e ∈ Ω := by
    rintro _ ⟨z, _, rfl⟩; exact z.2
  have hΩU_rU : ∀ z : ΩU, r ⟨z.1, hΩU_mem z.1 z.2⟩ ∈ (U : Set X) := by
    rintro ⟨e, ⟨⟨e', he'Ω⟩, he'U, rfl⟩⟩
    exact he'U
  let rU : C(ΩU, U) :=
    ⟨fun z ↦ ⟨r ⟨z.1, hΩU_mem z.1 z.2⟩, hΩU_rU z⟩,
      Continuous.subtype_mk
        (r.continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) _⟩
  refine ⟨E, hN, hS, i ∘ Subtype.val, hi.comp IsEmbedding.subtypeVal, ΩU, hΩU_open, hΩU_sub, rU, ?_⟩
  intro x hx
  apply Subtype.ext
  exact hr x.1 (hΩU_mem (i x.1) hx)

/-- Non-separable Kuratowski isometric embedding of any nonempty metric space `X : Type u` into
`lp (fun _ : X ↦ ℝ) ∞ : Type u`. -/
private theorem exists_isometry_lp_infty (X : Type u) [MetricSpace X] [Nonempty X] :
    ∃ f : X → lp (fun _ : X ↦ ℝ) ⊤, Isometry f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let f : X → lp (fun _ : X ↦ ℝ) ⊤ := fun x ↦
    ⟨fun z ↦ dist x z - dist x₀ z, by
      apply memℓp_infty
      refine ⟨dist x x₀, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [Real.norm_eq_abs] using abs_dist_sub_le x x₀ z⟩
  refine ⟨f, Isometry.of_dist_eq fun a b ↦ le_antisymm ?_ ?_⟩
  · rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le dist_nonneg fun z ↦ ?_
    change |dist a z - dist x₀ z - (dist b z - dist x₀ z)| ≤ dist a b
    have hEq : dist a z - dist x₀ z - (dist b z - dist x₀ z) = dist a z - dist b z := by ring
    rw [hEq]
    exact abs_dist_sub_le a b z
  · have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero (f a - f b) b
    rw [← dist_eq_norm] at hle
    have hval : ‖(f a - f b) b‖ = dist a b := by
      change |dist a b - dist x₀ b - (dist b b - dist x₀ b)| = dist a b
      rw [dist_self]
      have hEq : dist a b - dist x₀ b - (0 - dist x₀ b) = dist a b := by ring
      rw [hEq, abs_of_nonneg dist_nonneg]
    rwa [hval] at hle

/-- **Every locally compact ANR is a normed neighborhood retract.** -/
theorem isNormedNeighborhoodRetract_of_locallyCompact_anr {X : Type u} [TopologicalSpace X]
    [LocallyCompactSpace X] (hX : IsAbsoluteNeighborhoodRetract X) :
    IsNormedNeighborhoodRetract X := by
  by_cases hne : Nonempty X
  · have : MetrizableSpace X := hX.metrizableSpace
    have hEmbed : ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (i : X → E),
        IsEmbedding i := by
      let _ : MetricSpace X := metrizableSpaceMetric X
      obtain ⟨f, hf⟩ := exists_isometry_lp_infty X
      exact ⟨lp (fun _ : X ↦ ℝ) ⊤, inferInstance, inferInstance, f, hf.isEmbedding⟩
    obtain ⟨E, hN, hS, i, hi⟩ := hEmbed
    let W : Set E := (closure (Set.range i) \ Set.range i)ᶜ
    have hW_open : IsOpen W := by
      rw [isOpen_iff_mem_nhds]
      intro e he
      by_cases hcl : e ∈ closure (Set.range i)
      · have hmem : e ∈ Set.range i := by
          by_contra hnot; exact he ⟨hcl, hnot⟩
        obtain ⟨x, rfl⟩ := hmem
        obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds x
        obtain ⟨V, hVK, hVopen, hxV⟩ := mem_nhds_iff.1 hKnhds
        obtain ⟨U, hUopen, hUi⟩ := hi.isInducing.isOpen_iff.1 hVopen
        have hixU : i x ∈ U := by change x ∈ i ⁻¹' U; rw [hUi]; exact hxV
        have hKi_closed : IsClosed (i '' K) := (hKcomp.image hi.continuous).isClosed
        have hU_sub : U ⊆ W := by
          intro e' he'U ⟨he'cl, he'not⟩
          have hmem_cl : e' ∈ closure (U ∩ Set.range i) := by
            rw [mem_closure_iff_nhds] at he'cl ⊢
            intro N hN
            obtain ⟨y, ⟨hyN, hyU⟩, hyR⟩ := he'cl (N ∩ U) (Filter.inter_mem hN (hUopen.mem_nhds he'U))
            exact ⟨y, hyN, hyU, hyR⟩
          have hinter : U ∩ Set.range i ⊆ i '' K := by
            rintro _ ⟨hyU, z, rfl⟩
            have hzV : z ∈ V := by rw [← hUi]; exact hyU
            exact ⟨z, hVK hzV, rfl⟩
          have he'K : e' ∈ i '' K :=
            hKi_closed.closure_eq ▸ closure_mono hinter hmem_cl
          obtain ⟨z, _, rfl⟩ := he'K
          exact he'not ⟨z, rfl⟩
        exact Filter.mem_of_superset (hUopen.mem_nhds hixU) hU_sub
      · exact Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hcl)
          fun e' he' ⟨he'cl, _⟩ ↦ he' he'cl
    have hrange_W : Set.range i ⊆ W := fun _ he ⟨_, hnot⟩ ↦ hnot he
    let iW : X → W := fun x ↦ ⟨i x, hrange_W ⟨x, rfl⟩⟩
    have hiW_emb : IsEmbedding iW :=
      IsEmbedding.of_comp (Continuous.subtype_mk hi.continuous _) continuous_subtype_val hi
    have hiW_closed_range : IsClosed (Set.range iW) := by
      have hEq : Set.range iW = (Subtype.val : W → E) ⁻¹' closure (Set.range i) := by
        ext ⟨e, heW⟩; constructor
        · rintro ⟨x, hx⟩
          have : i x = e := congrArg Subtype.val hx
          exact subset_closure ⟨x, this⟩
        · intro hecl
          have heR : e ∈ Set.range i := by
            by_contra hnot; exact heW ⟨hecl, hnot⟩
          obtain ⟨x, rfl⟩ := heR
          exact ⟨x, rfl⟩
      rw [hEq]
      exact isClosed_closure.preimage continuous_subtype_val
    have hiW_closedEmb : IsClosedEmbedding iW := ⟨hiW_emb, hiW_closed_range⟩
    obtain ⟨Ω₀, hΩ₀open, hΩ₀sub, r₀, hr₀⟩ := hX.2 W iW hiW_closedEmb
    let Ω : Set E := Subtype.val '' Ω₀
    have hΩ_open : IsOpen Ω := hW_open.isOpenMap_subtype_val _ hΩ₀open
    have hΩ_sub : Set.range i ⊆ Ω := by
      rintro _ ⟨x, rfl⟩
      exact ⟨iW x, hΩ₀sub ⟨x, rfl⟩, rfl⟩
    have hΩ_memW : ∀ e ∈ Ω, e ∈ W := by rintro _ ⟨w, _, rfl⟩; exact w.2
    have hΩ_memΩ₀ : ∀ z : Ω, (⟨z.1, hΩ_memW z.1 z.2⟩ : W) ∈ Ω₀ := by
      rintro ⟨_, ⟨w, hw, rfl⟩⟩; exact hw
    let r : C(Ω, X) :=
      ⟨fun z ↦ r₀ ⟨⟨z.1, hΩ_memW z.1 z.2⟩, hΩ_memΩ₀ z⟩,
        r₀.continuous.comp (Continuous.subtype_mk
          (Continuous.subtype_mk continuous_subtype_val _) _)⟩
    refine ⟨E, hN, hS, i, hi, Ω, hΩ_open, hΩ_sub, r, fun x hx ↦ hr₀ x _⟩
  · have : IsEmpty X := not_nonempty_iff.1 hne
    refine ⟨ULift.{u} ℝ, inferInstance, inferInstance, isEmptyElim,
      ⟨⟨by apply TopologicalSpace.ext; funext s; simp [Set.eq_empty_of_isEmpty s]⟩,
        isEmptyElim⟩,
      ∅, isOpen_empty, by rintro _ ⟨x, _⟩; exact isEmptyElim x,
      ⟨fun z ↦ False.elim z.2, continuous_of_discreteTopology⟩, fun x _ ↦ isEmptyElim x⟩

/-! ### Section 2: Open-cover refinements, close maps, and null-homotopy pullback -/

/-- A point-indexed open cover of `Y`: each `𝒰 y` is open and contains `y`. -/
@[expose] def IsOpenCover {Y : Type u} [TopologicalSpace Y] (𝒰 : Y → Set Y) : Prop :=
  ∀ y, IsOpen (𝒰 y) ∧ y ∈ 𝒰 y

/-- Star refinement of an open cover on a metrizable space. -/
private theorem exists_starRefinement_of_metrizable {Y : Type u} [TopologicalSpace Y]
    [MetrizableSpace Y] {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Y → Set Y, IsOpenCover 𝒱 ∧ ∀ y, ∃ c, ∀ a, y ∈ 𝒱 a → 𝒱 a ⊆ 𝒰 c := by
  let _ : MetricSpace Y := metrizableSpaceMetric Y
  obtain ⟨W, hWopen, hWcov, hWlf, hWsub⟩ :=
    precise_refinement 𝒰 (fun y ↦ (h𝒰 y).1)
      (by rw [Set.eq_univ_iff_forall]; intro y; exact Set.mem_iUnion.2 ⟨y, (h𝒰 y).2⟩)
  obtain ⟨F, hFcov, hFclosed, hFsub⟩ :=
    exists_subset_iUnion_closed_subset isClosed_univ hWopen (fun x _ ↦ hWlf.point_finite x)
      (hWcov ▸ Subset.rfl)
  have hFlf : LocallyFinite F := hWlf.subset hFsub
  let 𝒱 : Y → Set Y := fun a ↦
    (⋂ b ∈ (hFlf.point_finite a).toFinset, W b) ∩
      (⋃ b : { b : Y // a ∉ F b }, F b.1)ᶜ
  have h𝒱open : ∀ a, IsOpen (𝒱 a) := fun a ↦
    (isOpen_biInter_finset fun b _ ↦ hWopen b).inter
      ((hFlf.comp_injective Subtype.val_injective).isClosed_iUnion (fun b ↦ hFclosed b.1)).isOpen_compl
  have h𝒱mem : ∀ a, a ∈ 𝒱 a := fun a ↦ by
    refine ⟨Set.mem_iInter₂.2 fun b hb ↦ hFsub b ((hFlf.point_finite a).mem_toFinset.1 hb), ?_⟩
    rintro hmem
    obtain ⟨⟨b, hnot⟩, hba⟩ := Set.mem_iUnion.1 hmem
    exact hnot hba
  refine ⟨𝒱, fun a ↦ ⟨h𝒱open a, h𝒱mem a⟩, fun y ↦ ?_⟩
  obtain ⟨c, hyFc⟩ := Set.mem_iUnion.1 (hFcov (Set.mem_univ y))
  refine ⟨c, fun a hya z hza ↦ ?_⟩
  have haFc : a ∈ F c := by
    by_contra hnot
    exact hya.2 (Set.mem_iUnion.2 ⟨⟨c, hnot⟩, hyFc⟩)
  have hzc : z ∈ W c :=
    Set.mem_iInter₂.1 hza.1 c ((hFlf.point_finite a).mem_toFinset.2 haFc)
  exact hWsub c hzc

/-- **Set-star refinement** of an open cover on a metrizable space (point-star twice = set-star). -/
private theorem exists_setStarRefinement_of_metrizable {Y : Type u} [TopologicalSpace Y]
    [MetrizableSpace Y] {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Y → Set Y, IsOpenCover 𝒱 ∧
      ∀ a, ∃ c, ∀ b, (𝒱 b ∩ 𝒱 a).Nonempty → 𝒱 b ⊆ 𝒰 c := by
  obtain ⟨𝒲, h𝒲, h𝒲star⟩ := exists_starRefinement_of_metrizable h𝒰
  obtain ⟨𝒱, h𝒱, h𝒱star⟩ := exists_starRefinement_of_metrizable h𝒲
  refine ⟨𝒱, h𝒱, fun a ↦ ?_⟩
  obtain ⟨c, hc⟩ := h𝒲star a
  refine ⟨c, fun b ⟨x, hxb, hxa⟩ ↦ ?_⟩
  obtain ⟨d, hd⟩ := h𝒱star x
  have ha𝒲 : a ∈ 𝒲 d := hd a hxa (h𝒱 a).2
  exact (hd b hxb).trans (hc d ha𝒲)

/-- Convex combination inside an open ball of a normed space stays in the ball. -/
private theorem convex_mem_ball {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₀ y z : E} {δ : ℝ} (hy : y ∈ Metric.ball x₀ δ) (hz : z ∈ Metric.ball x₀ δ) (t : I) :
    (1 - (t : ℝ)) • y + (t : ℝ) • z ∈ Metric.ball x₀ δ := by
  rw [Metric.mem_ball, dist_eq_norm] at hy hz ⊢
  have hEq : (1 - (t : ℝ)) • y + (t : ℝ) • z - x₀ =
      (1 - (t : ℝ)) • (y - x₀) + (t : ℝ) • (z - x₀) := by
    have h1 : x₀ = (1 - (t : ℝ)) • x₀ + (t : ℝ) • x₀ := by
      rw [← add_smul, sub_add_cancel, one_smul]
    conv_lhs => rw [h1]
    rw [smul_sub, smul_sub]
    abel
  rw [hEq]
  have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  calc ‖(1 - (t : ℝ)) • (y - x₀) + (t : ℝ) • (z - x₀)‖
      ≤ ‖(1 - (t : ℝ)) • (y - x₀)‖ + ‖(t : ℝ) • (z - x₀)‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖y - x₀‖ + (t : ℝ) * ‖z - x₀‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    _ < (1 - (t : ℝ)) * δ + (t : ℝ) * δ := by
        by_cases h0 : (t : ℝ) = 0
        · rw [h0]; linarith
        · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
          have h1 : (1 - (t : ℝ)) * ‖y - x₀‖ ≤ (1 - (t : ℝ)) * δ :=
            mul_le_mul_of_nonneg_left hy.le h1t
          have h2 : (t : ℝ) * ‖z - x₀‖ < (t : ℝ) * δ :=
            mul_lt_mul_of_pos_left hz htpos
          linarith
    _ = δ := by ring

/-- Finite convex combination of points inside an open ball of a normed space stays in the ball. -/
private theorem finset_convex_mem_ball {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {s : Finset ι} {w : ι → ℝ} (hw : ∀ a ∈ s, 0 ≤ w a) (hsum : ∑ a ∈ s, w a = 1)
    {f : ι → E} {x₀ : E} {δ : ℝ} (hf : ∀ a ∈ s, f a ∈ Metric.ball x₀ δ) :
    (∑ a ∈ s, w a • f a) ∈ Metric.ball x₀ δ := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : (∑ a ∈ s, w a • f a) - x₀ = ∑ a ∈ s, w a • (f a - x₀) := by
    have hx₀ : x₀ = ∑ a ∈ s, w a • x₀ := by
      have : ∀ (t : Finset ι), (∑ a ∈ t, w a) • x₀ = ∑ a ∈ t, w a • x₀ := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => simp [Finset.sum_insert ha, add_smul, ih]
      rw [← this s, hsum, one_smul]
    conv_lhs => rw [hx₀]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ (smul_sub _ _ _).symm
  rw [hsub]
  have hex : ∃ a ∈ s, 0 < w a := by
    by_contra hall; push Not at hall
    have h0 : ∑ a ∈ s, w a = 0 := Finset.sum_eq_zero fun a ha ↦ le_antisymm (hall a ha) (hw a ha)
    linarith
  obtain ⟨a₀, ha₀, hwa₀⟩ := hex
  calc ‖∑ a ∈ s, w a • (f a - x₀)‖
      ≤ ∑ a ∈ s, ‖w a • (f a - x₀)‖ := norm_sum_le _ _
    _ = ∑ a ∈ s, w a * ‖f a - x₀‖ :=
        Finset.sum_congr rfl fun a ha ↦ by rw [norm_smul, Real.norm_of_nonneg (hw a ha)]
    _ < ∑ a ∈ s, w a * δ := by
        refine Finset.sum_lt_sum (fun a ha ↦ ?_) ⟨a₀, ha₀, ?_⟩
        · have hlt := Metric.mem_ball.1 (hf a ha)
          rw [dist_eq_norm] at hlt
          exact mul_le_mul_of_nonneg_left hlt.le (hw a ha)
        · have hlt := Metric.mem_ball.1 (hf a₀ ha₀)
          rw [dist_eq_norm] at hlt
          exact mul_lt_mul_of_pos_left hlt hwa₀
    _ = δ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The inclusion `V ↪ W` of open subsets is null-homotopic inside `W`. -/
private def IsNullHomotopicInclusion {Y : Type u} [TopologicalSpace Y] (V W : Set Y) : Prop :=
  ∃ hsub : V ⊆ W, ∃ (y₀ : W) (H : C(V × I, W)),
    (∀ z : V, H (z, 0) = ⟨z.1, hsub z.2⟩) ∧ (∀ z : V, H (z, 1) = y₀)

/-- `𝒱` set-star-null-refines `𝒰` if for every `a`, the star of `𝒱 a` is contained in an open set
`W` whose inclusion into some `𝒰 c` is null-homotopic. -/
private def SetStarNullRefines {Y : Type u} [TopologicalSpace Y] (𝒱 𝒰 : Y → Set Y) : Prop :=
  ∀ a, ∃ (W : Opens Y) (c : Y), IsNullHomotopicInclusion W.1 (𝒰 c) ∧
    ∀ b, (𝒱 b ∩ 𝒱 a).Nonempty → 𝒱 b ⊆ W.1

private theorem SetStarNullRefines.refines {Y : Type u} [TopologicalSpace Y]
    {𝒱 𝒰 : Y → Set Y} (h𝒱 : IsOpenCover 𝒱) (h : SetStarNullRefines 𝒱 𝒰) :
    ∀ a, ∃ c, 𝒱 a ⊆ 𝒰 c := fun a ↦ by
  obtain ⟨W, c, ⟨hWsub, _⟩, hstar⟩ := h a
  exact ⟨c, (hstar a ⟨a, (h𝒱 a).2, (h𝒱 a).2⟩).trans hWsub⟩

/-- **Null-homotopy refinement** on a normed neighborhood retract: every open cover `𝒰` admits a
refining open cover `𝒱` such that each inclusion `𝒱 y ↪ 𝒰 y` is null-homotopic. -/
private theorem exists_nullHomotopyRefinement {Y : Type u} [TopologicalSpace Y]
    (hY : IsNormedNeighborhoodRetract Y) {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Y → Set Y, IsOpenCover 𝒱 ∧ ∀ y, IsNullHomotopicInclusion (𝒱 y) (𝒰 y) := by
  obtain ⟨E, _, _, i, hi, Ω, hΩopen, hΩsub, r, hr⟩ := hY
  have hball (y : Y) : ∃ δ > 0, Metric.ball (i y) δ ⊆ Subtype.val '' (r ⁻¹' 𝒰 y) := by
    let O : Set E := Subtype.val '' (r ⁻¹' 𝒰 y)
    have hO_open : IsOpen O := hΩopen.isOpenMap_subtype_val _ ((h𝒰 y).1.preimage r.continuous)
    have hiyO : i y ∈ O := ⟨⟨i y, hΩsub ⟨y, rfl⟩⟩, by change r _ ∈ 𝒰 y; rw [hr y]; exact (h𝒰 y).2, rfl⟩
    exact Metric.isOpen_iff.1 hO_open (i y) hiyO
  choose δ hδpos hδsub using hball
  let 𝒱 : Y → Set Y := fun y ↦ i ⁻¹' Metric.ball (i y) (δ y)
  have h𝒱open : ∀ y, IsOpen (𝒱 y) := fun y ↦ Metric.isOpen_ball.preimage hi.continuous
  have h𝒱mem : ∀ y, y ∈ 𝒱 y := fun y ↦ Metric.mem_ball_self (hδpos y)
  have hball_Ω (y : Y) {e : E} (he : e ∈ Metric.ball (i y) (δ y)) : e ∈ Ω := by
    obtain ⟨z, _, rfl⟩ := hδsub y he; exact z.2
  have hball_𝒰 (y : Y) {e : E} (he : e ∈ Metric.ball (i y) (δ y)) :
      r ⟨e, hball_Ω y he⟩ ∈ 𝒰 y := by
    obtain ⟨z, hz, hze⟩ := hδsub y he
    have : (⟨e, hball_Ω y he⟩ : Ω) = z := Subtype.ext hze.symm
    rw [this]; exact hz
  refine ⟨𝒱, fun y ↦ ⟨h𝒱open y, h𝒱mem y⟩, fun y ↦ ?_⟩
  have hsub : 𝒱 y ⊆ 𝒰 y := fun z hz ↦ by
    have := hball_𝒰 y hz
    rwa [hr z _] at this
  let seg (q : 𝒱 y × I) : E := (1 - (q.2 : ℝ)) • i q.1.1 + (q.2 : ℝ) • i y
  have hseg_ball (q : 𝒱 y × I) : seg q ∈ Metric.ball (i y) (δ y) :=
    convex_mem_ball q.1.2 (Metric.mem_ball_self (hδpos y)) q.2
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hi.continuous.comp (continuous_subtype_val.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
  let H : C(𝒱 y × I, 𝒰 y) :=
    ⟨fun q ↦ ⟨r ⟨seg q, hball_Ω y (hseg_ball q)⟩, hball_𝒰 y (hseg_ball q)⟩,
      Continuous.subtype_mk
        (r.continuous.comp (Continuous.subtype_mk hseg_cont _)) _⟩
  refine ⟨hsub, ⟨y, (h𝒰 y).2⟩, H, fun z ↦ ?_, fun z ↦ ?_⟩
  · apply Subtype.ext
    have h0 : seg (z, 0) = i z.1 := by simp [seg]
    change r ⟨seg (z, 0), _⟩ = z.1
    rw [show (⟨seg (z, 0), hball_Ω y (hseg_ball (z, 0))⟩ : Ω) = ⟨i z.1, hΩsub ⟨z.1, rfl⟩⟩ from
      Subtype.ext h0, hr z.1]
  · apply Subtype.ext
    have h1 : seg (z, 1) = i y := by simp [seg]
    change r ⟨seg (z, 1), _⟩ = y
    rw [show (⟨seg (z, 1), hball_Ω y (hseg_ball (z, 1))⟩ : Ω) = ⟨i y, hΩsub ⟨y, rfl⟩⟩ from
      Subtype.ext h1, hr y]

/-- Every open cover of a normed neighborhood retract admits a set-star-null refinement. -/
private theorem exists_setStarNullRefinement {Y : Type u} [TopologicalSpace Y]
    (hY : IsNormedNeighborhoodRetract Y) {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Y → Set Y, IsOpenCover 𝒱 ∧ SetStarNullRefines 𝒱 𝒰 := by
  have : MetrizableSpace Y := hY.metrizableSpace
  obtain ⟨𝒲, h𝒲, h𝒲null⟩ := exists_nullHomotopyRefinement hY h𝒰
  obtain ⟨𝒱, h𝒱, h𝒱star⟩ := exists_setStarRefinement_of_metrizable h𝒲
  refine ⟨𝒱, h𝒱, fun a ↦ ?_⟩
  obtain ⟨c, hc⟩ := h𝒱star a
  exact ⟨⟨𝒲 c, (h𝒲 c).1⟩, c, h𝒲null c, hc⟩

/-- Build an infinite chain of open covers `𝒱 : ℕ → Y → Set Y` starting at `𝒱 0 = 𝒰` where each
`𝒱 (k + 1)` set-star-null-refines `𝒱 k`. -/
private theorem exists_setStarNullChain {Y : Type u} [TopologicalSpace Y]
    (hY : IsNormedNeighborhoodRetract Y) {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : ℕ → Y → Set Y, 𝒱 0 = 𝒰 ∧ (∀ k, IsOpenCover (𝒱 k)) ∧
      ∀ k, SetStarNullRefines (𝒱 (k + 1)) (𝒱 k) := by
  let step (p : { 𝒲 : Y → Set Y // IsOpenCover 𝒲 }) : { 𝒲 : Y → Set Y // IsOpenCover 𝒲 } :=
    ⟨Classical.choose (exists_setStarNullRefinement hY p.2),
      (Classical.choose_spec (exists_setStarNullRefinement hY p.2)).1⟩
  let chain : ℕ → { 𝒲 : Y → Set Y // IsOpenCover 𝒲 } :=
    Nat.rec ⟨𝒰, h𝒰⟩ (fun _ prev ↦ step prev)
  refine ⟨fun k ↦ (chain k).1, rfl, fun k ↦ (chain k).2, fun k ↦ ?_⟩
  exact (Classical.choose_spec (exists_setStarNullRefinement hY (chain k).2)).2

private theorem chain_refines_of_le {Y : Type u} [TopologicalSpace Y]
    {𝒱 : ℕ → Y → Set Y} (hcov : ∀ k, IsOpenCover (𝒱 k))
    (hstep : ∀ k, SetStarNullRefines (𝒱 (k + 1)) (𝒱 k))
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ a, ∃ c, 𝒱 n a ⊆ 𝒱 m c := by
  induction hmn with
  | refl => exact fun a ↦ ⟨a, Subset.rfl⟩
  | step hle ih =>
    intro a
    obtain ⟨b, hb⟩ := (hstep _).refines (hcov _) a
    obtain ⟨c, hc⟩ := ih b
    exact ⟨c, hb.trans hc⟩

/-- **Close maps into a normed neighborhood retract are homotopic via small tracks.** -/
private theorem exists_closeMaps_homotopy {Y : Type u} [TopologicalSpace Y]
    (hY : IsNormedNeighborhoodRetract Y) {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ 𝒱 : Y → Set Y, IsOpenCover 𝒱 ∧
      ∀ {Z : Type*} [TopologicalSpace Z] (f g : C(Z, Y)),
        (∀ z, ∃ a, f z ∈ 𝒱 a ∧ g z ∈ 𝒱 a) →
        ∃ H : C(Z × I, Y), (∀ z, H (z, 0) = f z) ∧ (∀ z, H (z, 1) = g z) ∧
          ∀ z, ∃ a, ∀ t : I, H (z, t) ∈ 𝒰 a := by
  obtain ⟨E, _, _, i, hi, Ω, hΩopen, hΩsub, r, hr⟩ := hY
  have hball (y : Y) : ∃ δ > 0, Metric.ball (i y) δ ⊆ Subtype.val '' (r ⁻¹' 𝒰 y) := by
    let O : Set E := Subtype.val '' (r ⁻¹' 𝒰 y)
    have hO_open : IsOpen O := hΩopen.isOpenMap_subtype_val _ ((h𝒰 y).1.preimage r.continuous)
    have hiyO : i y ∈ O := ⟨⟨i y, hΩsub ⟨y, rfl⟩⟩, by change r _ ∈ 𝒰 y; rw [hr y]; exact (h𝒰 y).2, rfl⟩
    exact Metric.isOpen_iff.1 hO_open (i y) hiyO
  choose δ hδpos hδsub using hball
  let 𝒱 : Y → Set Y := fun y ↦ i ⁻¹' Metric.ball (i y) (δ y)
  have hball_Ω (y : Y) {e : E} (he : e ∈ Metric.ball (i y) (δ y)) : e ∈ Ω := by
    obtain ⟨z, _, rfl⟩ := hδsub y he; exact z.2
  have hball_𝒰 (y : Y) {e : E} (he : e ∈ Metric.ball (i y) (δ y)) :
      r ⟨e, hball_Ω y he⟩ ∈ 𝒰 y := by
    obtain ⟨z, hz, hze⟩ := hδsub y he
    have : (⟨e, hball_Ω y he⟩ : Ω) = z := Subtype.ext hze.symm
    rw [this]; exact hz
  refine ⟨𝒱, fun y ↦ ⟨Metric.isOpen_ball.preimage hi.continuous, Metric.mem_ball_self (hδpos y)⟩, ?_⟩
  intro Z _ f g hclose
  let seg (q : Z × I) : E := (1 - (q.2 : ℝ)) • i (f q.1) + (q.2 : ℝ) • i (g q.1)
  have hseg_mem (q : Z × I) : seg q ∈ Ω := by
    obtain ⟨a, hfa, hga⟩ := hclose q.1
    exact hball_Ω a (convex_mem_ball hfa hga q.2)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hi.continuous.comp (f.continuous.comp continuous_fst))).add
      ((continuous_subtype_val.comp continuous_snd).smul
        (hi.continuous.comp (g.continuous.comp continuous_fst)))
  let H : C(Z × I, Y) :=
    ⟨fun q ↦ r ⟨seg q, hseg_mem q⟩, r.continuous.comp (Continuous.subtype_mk hseg_cont _)⟩
  refine ⟨H, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h0 : seg (z, 0) = i (f z) := by simp [seg]
    change r ⟨seg (z, 0), _⟩ = f z
    rw [show (⟨seg (z, 0), hseg_mem (z, 0)⟩ : Ω) = ⟨i (f z), hΩsub ⟨f z, rfl⟩⟩ from Subtype.ext h0,
      hr (f z)]
  · have h1 : seg (z, 1) = i (g z) := by simp [seg]
    change r ⟨seg (z, 1), _⟩ = g z
    rw [show (⟨seg (z, 1), hseg_mem (z, 1)⟩ : Ω) = ⟨i (g z), hΩsub ⟨g z, rfl⟩⟩ from Subtype.ext h1,
      hr (g z)]
  · obtain ⟨a, hfa, hga⟩ := hclose z
    exact ⟨a, fun t ↦ hball_𝒰 a (convex_mem_ball hfa hga t)⟩

/-- Concatenate two continuous homotopies `H₁, H₂ : Z × I → W` matching at `H₁ (·, 1) = H₂ (·, 0)`. -/
private def concatH {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) : C(Z × I, W) :=
  let t1 (t : I) : I := ⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  let t2 (t : I) : I := ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have ht1 : Continuous t1 :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have ht2 : Continuous t2 :=
    Continuous.subtype_mk (((continuous_const.mul continuous_subtype_val).sub continuous_const).max
      continuous_const) _
  let f : Z × I → W := fun q ↦ if (q.2 : ℝ) ≤ 1 / 2 then H₁ (q.1, t1 q.2) else H₂ (q.1, t2 q.2)
  have hcont : Continuous f := by
    let C₁ : Set (Z × I) := { q | (q.2 : ℝ) ≤ 1 / 2 }
    let C₂ : Set (Z × I) := { q | 1 / 2 ≤ (q.2 : ℝ) }
    have hC₁ : IsClosed C₁ := isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
    have hcov : C₁ ∪ C₂ = Set.univ := by ext q; simp [C₁, C₂, le_total]
    have hc1 : ContinuousOn f C₁ :=
      (H₁.continuous.comp (continuous_fst.prodMk (ht1.comp continuous_snd))).continuousOn.congr
        fun q hq ↦ by
          dsimp only [f]; split_ifs with h
          · rfl
          · exact absurd hq h
    have hc2 : ContinuousOn f C₂ :=
      (H₂.continuous.comp (continuous_fst.prodMk (ht2.comp continuous_snd))).continuousOn.congr
        fun q hq ↦ by
          dsimp only [f]; split_ifs with h
          · have heq : (q.2 : ℝ) = 1 / 2 := le_antisymm h hq
            have h1 : t1 q.2 = 1 := Subtype.ext (by change min (2 * (q.2 : ℝ)) 1 = 1; rw [heq]; norm_num)
            have h2 : t2 q.2 = 0 := Subtype.ext (by change max (2 * (q.2 : ℝ) - 1) 0 = 0; rw [heq]; norm_num)
            change H₁ (q.1, t1 q.2) = H₂ (q.1, t2 q.2)
            rw [h1, h2, hmatch q.1]
          · rfl
    rw [← continuousOn_univ, ← hcov]
    exact hc1.union_of_isClosed hc2 hC₁ hC₂
  ⟨f, hcont⟩

private theorem concatH_zero {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) (z : Z) :
    concatH H₁ H₂ hmatch (z, 0) = H₁ (z, 0) := by
  dsimp only [concatH, ContinuousMap.coe_mk]
  split_ifs with h
  · exact congrArg H₁ (Prod.ext rfl (Subtype.ext (by norm_num)))
  · exfalso; apply h; norm_num

private theorem concatH_one {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0)) (z : Z) :
    concatH H₁ H₂ hmatch (z, 1) = H₂ (z, 1) := by
  dsimp only [concatH, ContinuousMap.coe_mk]
  split_ifs with h
  · exfalso; norm_num at h
  · exact congrArg H₂ (Prod.ext rfl (Subtype.ext (by norm_num)))

private theorem concatH_mem {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    (H₁ H₂ : C(Z × I, W)) (hmatch : ∀ z, H₁ (z, 1) = H₂ (z, 0))
    {P : W → Prop} {z : Z} (h₁ : ∀ t, P (H₁ (z, t))) (h₂ : ∀ t, P (H₂ (z, t))) (t : I) :
    P (concatH H₁ H₂ hmatch (z, t)) := by
  dsimp only [concatH, ContinuousMap.coe_mk]
  split_ifs
  · exact h₁ _
  · exact h₂ _

/-- **Pullback of null-homotopic inclusions.** If `V ↪ W` is null-homotopic and `p|_W : p⁻¹ W → W`
is a homotopy equivalence, then `p⁻¹ V ↪ p⁻¹ W` is null-homotopic. -/
private theorem nullHomotopic_preimage_of_isHomotopyEquivalence
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
    {V W : Opens Y} (hnull : IsNullHomotopicInclusion V.1 W.1)
    (heq : IsHomotopyEquivalence (p.restrictPreimage W)) :
    IsNullHomotopicInclusion (p ⁻¹' V.1) (p ⁻¹' W.1) := by
  obtain ⟨hVW, y₀, HY, hHY0, hHY1⟩ := hnull
  obtain ⟨e, he⟩ := heq
  let qW : C(W, preimageOpens p W) := e.invFun
  have hL_ex : (qW.comp (p.restrictPreimage W)).Homotopic (ContinuousMap.id _) := he ▸ e.left_inv
  obtain ⟨hL⟩ := hL_ex
  let incX : C(p ⁻¹' V.1, p ⁻¹' W.1) :=
    ⟨fun x ↦ ⟨x.1, hVW x.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩
  let H₁ : C((p ⁻¹' V.1) × I, p ⁻¹' W.1) :=
    ⟨fun q ↦ hL.toFun (unitInterval.symm q.2, incX q.1),
      hL.continuous_toFun.comp ((unitInterval.continuous_symm.comp continuous_snd).prodMk
        (incX.continuous.comp continuous_fst))⟩
  let H₂ : C((p ⁻¹' V.1) × I, p ⁻¹' W.1) :=
    ⟨fun q ↦ qW (HY (⟨p q.1.1, q.1.2⟩, q.2)),
      qW.continuous.comp (HY.continuous.comp
        ((Continuous.subtype_mk (p.continuous.comp (continuous_subtype_val.comp continuous_fst)) _).prodMk
          continuous_snd))⟩
  have hmatch : ∀ x : p ⁻¹' V.1, H₁ (x, 1) = H₂ (x, 0) := fun x ↦ by
    dsimp only [H₁, H₂, ContinuousMap.coe_mk]
    rw [unitInterval.symm_one, hL.map_zero_left, hHY0]
    rfl
  let H := concatH H₁ H₂ hmatch
  refine ⟨Set.preimage_mono hVW, qW y₀, H, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [concatH_zero]
    dsimp only [H₁, ContinuousMap.coe_mk]
    rw [unitInterval.symm_zero, hL.map_one_left]; rfl
  · rw [concatH_one]
    dsimp only [H₂, ContinuousMap.coe_mk]
    rw [hHY1]

/-- Restricting `p` to an open subset `U ⊆ Y` preserves `RestrictsToHomotopyEquivalences`. -/
private theorem restrictsToHomotopyEquivalences_restrictPreimage
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X, Y)}
    (hR : RestrictsToHomotopyEquivalences p) (U : Opens Y) :
    RestrictsToHomotopyEquivalences (p.restrictPreimage U) := by
  intro V
  let V' : Opens Y := ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtype_val _ V.isOpen⟩
  obtain ⟨e, he⟩ := hR V'
  have hmemU : ∀ y : V', y.1 ∈ (U : Set Y) := fun y ↦ let ⟨u, _, hu⟩ := y.2; hu ▸ u.2
  have hmemV : ∀ y : V', (⟨y.1, hmemU y⟩ : U) ∈ (V : Set U) := fun y ↦ by
    obtain ⟨u, hu, heq⟩ := y.2
    have hEq : (⟨y.1, hmemU y⟩ : U) = u := Subtype.ext heq.symm
    rwa [hEq]
  let eY : V ≃ₜ V' :=
    { toFun := fun v ↦ ⟨v.1.1, ⟨v.1, v.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hmemU y⟩, hmemV y⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _ }
  have hXmemU : ∀ x : p ⁻¹' (V' : Set Y), p x.1 ∈ (U : Set Y) := fun x ↦ by
    obtain ⟨u, _, hu⟩ := x.2; rw [← hu]; exact u.2
  have hXmemV : ∀ x : p ⁻¹' (V' : Set Y),
      (p.restrictPreimage U) ⟨x.1, hXmemU x⟩ ∈ (V : Set U) := fun x ↦ by
    obtain ⟨u, hu, heq⟩ := x.2
    have hEq : (p.restrictPreimage U) ⟨x.1, hXmemU x⟩ = u := Subtype.ext heq.symm
    rwa [hEq]
  let eX : ((p.restrictPreimage U) ⁻¹' (V : Set U)) ≃ₜ (p ⁻¹' (V' : Set Y)) :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨(p.restrictPreimage U) x.1, x.2, rfl⟩⟩
      invFun := fun x ↦ ⟨⟨x.1, hXmemU x⟩, hXmemV x⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        (Continuous.subtype_mk continuous_subtype_val _) _ }
  refine ⟨eX.toHomotopyEquiv.trans (e.trans eY.symm.toHomotopyEquiv), ?_⟩
  ext x
  change (eY.symm (e.toFun (eX x))).1.1 = p x.1.1
  rw [he]; rfl

/-! ### Section 3: Locally finite simplicial complex domination -/

/-- **Locally finite simplicial complex domination.** Every locally compact normed neighborhood
retract `Y` is `𝒰`-dominated by the realization of a locally finite simplicial complex `N` on `Y`,
for every open cover `𝒰` of `Y`. -/
theorem exists_locallyFiniteComplex_domination {Y : Type u} [TopologicalSpace Y]
    [LocallyCompactSpace Y] (hY : IsNormedNeighborhoodRetract Y)
    {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ (N : SimplicialComplex Y) (_ : N.IsLocallyFinite)
      (φ : C(Y, Realization N)) (ψ : C(Realization N, Y)) (H : C(Y × I, Y)),
      (∀ y, H (y, 0) = y) ∧ (∀ y, H (y, 1) = ψ (φ y)) ∧
      (∀ y, ∃ a, ∀ t : I, H (y, t) ∈ 𝒰 a) := by
  have hMet : MetrizableSpace Y := hY.metrizableSpace
  have hPar : ParacompactSpace Y := by let _ := metrizableSpaceMetric Y; infer_instance
  have hNorm : NormalSpace Y := by let _ := metrizableSpaceMetric Y; infer_instance
  obtain ⟨E, _, _, i, hi, Ω, hΩopen, hΩsub, r, hr⟩ := hY
  -- For each `y`, pick `δ y > 0` and open `V y` with compact closure `K y`, `y ∈ V y`,
  -- `V y ⊆ i⁻¹(ball (i y) (δ y))`, and `ball (i y) (3 * δ y) ⊆ r⁻¹(𝒰 y) ⊆ Ω`.
  have hdata (y : Y) : ∃ (δ : ℝ) (V K : Set Y), 0 < δ ∧ IsOpen V ∧ y ∈ V ∧
      IsCompact K ∧ V ⊆ K ∧ V ⊆ i ⁻¹' Metric.ball (i y) δ ∧
      Metric.ball (i y) (3 * δ) ⊆ Subtype.val '' (r ⁻¹' 𝒰 y) := by
    let O : Set E := Subtype.val '' (r ⁻¹' 𝒰 y)
    have hO_open : IsOpen O := hΩopen.isOpenMap_subtype_val _ ((h𝒰 y).1.preimage r.continuous)
    have hiyO : i y ∈ O := ⟨⟨i y, hΩsub ⟨y, rfl⟩⟩, by change r _ ∈ 𝒰 y; rw [hr y]; exact (h𝒰 y).2, rfl⟩
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.isOpen_iff.1 hO_open (i y) hiyO
    obtain ⟨K, hKcomp, hKnhds⟩ := exists_compact_mem_nhds y
    obtain ⟨V₀, hV₀K, hV₀open, hyV₀⟩ := mem_nhds_iff.1 hKnhds
    let δ : ℝ := ε / 3
    have hδpos : 0 < δ := by positivity
    let V : Set Y := V₀ ∩ i ⁻¹' Metric.ball (i y) δ
    refine ⟨δ, V, K, hδpos, hV₀open.inter (Metric.isOpen_ball.preimage hi.continuous),
      ⟨hyV₀, Metric.mem_ball_self hδpos⟩, hKcomp, Set.inter_subset_left.trans hV₀K,
      Set.inter_subset_right, ?_⟩
    have h3 : 3 * δ = ε := by dsimp only [δ]; ring
    rw [h3]; exact hεsub
  choose δ V K hδpos hVopen hyV hKcomp hVK hVball h3ball using hdata
  have hball_Ω (a : Y) {e : E} (he : e ∈ Metric.ball (i a) (3 * δ a)) : e ∈ Ω := by
    obtain ⟨z, _, rfl⟩ := h3ball a he; exact z.2
  have hball_𝒰 (a : Y) {e : E} (he : e ∈ Metric.ball (i a) (3 * δ a)) :
      r ⟨e, hball_Ω a he⟩ ∈ 𝒰 a := by
    obtain ⟨z, hz, hze⟩ := h3ball a he
    have : (⟨e, hball_Ω a he⟩ : Ω) = z := Subtype.ext hze.symm
    rw [this]; exact hz
  obtain ⟨ρ, hρsub⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ V hVopen
    (by intro y _; exact Set.mem_iUnion.2 ⟨y, hyV y⟩)
  -- Define the nerve `N` of `ρ`: nonempty finite `s` whose open supports have a common point
  -- in `⋂ a ∈ s, tsupport (ρ a)`.
  let N : SimplicialComplex Y :=
    { simplices := { s : Finset Y | s.Nonempty ∧ ∃ y : Y, ∀ a ∈ s, y ∈ tsupport (ρ a) }
      nonempty_of_mem := fun hs ↦ hs.1
      down_closed := fun hs hts ht ↦ ⟨ht, let ⟨y, hy⟩ := hs.2; ⟨y, fun a ha ↦ hy a (hts ha)⟩⟩ }
  -- Local finiteness of `N`: `tsupport (ρ a) ⊆ V a ⊆ K a` is compact, and `ρ.locallyFinite_tsupport`
  -- meets every compact set in finitely many indices!
  have hLF : N.IsLocallyFinite := by
    intro a
    have hKts : IsCompact (tsupport (ρ a)) :=
      (hKcomp a).of_isClosed_subset (isClosed_tsupport _) ((hρsub a).trans (hVK a))
    have hfin_adj : { b : Y | (tsupport (ρ a) ∩ tsupport (ρ b)).Nonempty }.Finite := by
      have hopen : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
          { b : Y | (tsupport (ρ b) ∩ U).Nonempty }.Finite := fun y ↦ by
        obtain ⟨M, hMnhds, hMfin⟩ := ρ.locallyFinite_tsupport y
        obtain ⟨U, hUM, hUopen, hyU⟩ := mem_nhds_iff.1 hMnhds
        exact ⟨U, hUopen, hyU, hMfin.subset fun b ⟨z, hz1, hz2⟩ ↦ ⟨z, hz1, hUM hz2⟩⟩
      choose U hUopen hyU hUfin using hopen
      obtain ⟨t, ht⟩ := hKts.elim_finite_subcover U hUopen (fun y _ ↦ Set.mem_iUnion.2 ⟨y, hyU y⟩)
      refine (t.finite_toSet.biUnion fun y _ ↦ hUfin y).subset fun b ⟨z, hza, hzb⟩ ↦ ?_
      obtain ⟨y, hyt, hzU⟩ := Set.mem_iUnion₂.1 (ht hza)
      exact Set.mem_iUnion₂.2 ⟨y, hyt, z, hzb, hzU⟩
    refine (hfin_adj.toFinset.powerset.finite_toSet).subset fun s ⟨⟨_, y, hy⟩, has⟩ ↦ ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro b hbs
    exact hfin_adj.mem_toFinset.2 ⟨y, hy a has, hy b hbs⟩
  -- Key max-`δ` ball property for every simplex `s ∈ N.simplices`!
  have hsimplex_ball : ∀ {s : Finset Y}, s ∈ N.simplices →
      ∃ a₀ ∈ s, ∀ a ∈ s, i a ∈ Metric.ball (i a₀) (3 * δ a₀) := by
    intro s ⟨hsne, y, hy⟩
    obtain ⟨a₀, ha₀s, ha₀max⟩ := Finset.exists_max_image s δ hsne
    refine ⟨a₀, ha₀s, fun a has ↦ ?_⟩
    have hya : dist (i y) (i a) < δ a := Metric.mem_ball.1 (hVball a (hρsub a (hy a has)))
    have hya₀ : dist (i y) (i a₀) < δ a₀ := Metric.mem_ball.1 (hVball a₀ (hρsub a₀ (hy a₀ ha₀s)))
    rw [Metric.mem_ball]
    calc dist (i a) (i a₀) ≤ dist (i a) (i y) + dist (i y) (i a₀) := dist_triangle _ _ _
      _ = dist (i y) (i a) + dist (i y) (i a₀) := by rw [dist_comm (i a)]
      _ < δ a + δ a₀ := add_lt_add hya hya₀
      _ ≤ δ a₀ + δ a₀ := by linarith [ha₀max a has]
      _ < 3 * δ a₀ := by linarith [hδpos a₀]
  -- Nerve map `φ : Y → |N|`.
  let φ : C(Y, Realization N) :=
    ⟨fun y ↦ ⟨fun a ↦ ρ a y, fun a ↦ ρ.nonneg a y,
      ⟨ρ.finsupport y,
        ⟨by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h1 := ρ.sum_finsupport (Set.mem_univ y)
          rw [hemp, Finset.sum_empty] at h1; exact zero_ne_one h1,
         ⟨y, fun a ha ↦ subset_tsupport (ρ a) ((ρ.mem_finsupport y).1 ha)⟩⟩,
        fun a ha ↦ by by_contra hne; exact ha ((ρ.mem_finsupport y).2 hne),
        ρ.sum_finsupport (Set.mem_univ y)⟩⟩,
      Continuous.subtype_mk (continuous_pi fun a ↦ (ρ a).continuous) _⟩
  -- Linear map `ψ_E : |N| → E` landing inside `Ω`, and `ψ := r ∘ ψ_E : |N| → Y`.
  let ψE : Realization N → E := fun w ↦ ∑ a ∈ w.supportSimplex, w.1 a • i a
  have hψE_mem (w : Realization N) : ψE w ∈ Ω := by
    obtain ⟨a₀, _, ha₀⟩ := hsimplex_ball w.supportSimplex_mem
    exact hball_Ω a₀ (finset_convex_mem_ball (fun a _ ↦ w.nonneg a)
      w.sum_supportSimplex_eq_one ha₀)
  have hψE_cont : Continuous ψE := by
    have hsum_cont : ∀ t : Finset Y, Continuous (fun w : Realization N ↦ ∑ a ∈ t, w.1 a • i a) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a t ha ih =>
        have hsum : (fun w : Realization N ↦ ∑ b ∈ insert a t, w.1 b • i b) =
            fun w ↦ w.1 a • i a + ∑ b ∈ t, w.1 b • i b := by
          funext w; exact Finset.sum_insert ha
        rw [hsum]
        exact ((Realization.continuous_apply a).smul continuous_const).add ih
    refine continuous_of_continuousOn_closedSimplex hLF ψE fun s _ ↦ ?_
    have heq : Set.EqOn ψE (fun w ↦ ∑ a ∈ s, w.1 a • i a) (closedSimplex N s) := fun w hw ↦ by
      dsimp only [ψE]
      refine Finset.sum_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw) fun a _ ha ↦ ?_
      rw [w.eq_zero_of_notMem_supportSimplex ha, zero_smul]
    exact (hsum_cont s).continuousOn.congr heq
  let ψ : C(Realization N, Y) :=
    ⟨fun w ↦ r ⟨ψE w, hψE_mem w⟩, r.continuous.comp (Continuous.subtype_mk hψE_cont _)⟩
  -- Straight-line `𝒰`-homotopy from `id_Y` to `ψ ∘ φ` inside `Ω`.
  let seg (q : Y × I) : E := (1 - (q.2 : ℝ)) • i q.1 + (q.2 : ℝ) • ψE (φ q.1)
  have hseg_ball (y : Y) : ∃ a₀ : Y, ∀ t : I, seg (y, t) ∈ Metric.ball (i a₀) (3 * δ a₀) := by
    let s := (φ y).supportSimplex
    have hsne : s.Nonempty := (φ y).supportSimplex_nonempty
    obtain ⟨a₀, ha₀s, ha₀max⟩ := Finset.exists_max_image s δ hsne
    have hdist_y : ∀ a ∈ s, dist (i y) (i a) < δ a := fun a ha ↦ by
      have hne : ρ a y ≠ 0 := ((φ y).mem_supportSimplex_iff a).1 ha
      exact Metric.mem_ball.1 (hVball a (hρsub a (subset_tsupport (ρ a) hne)))
    have hiy : i y ∈ Metric.ball (i a₀) (3 * δ a₀) := by
      rw [Metric.mem_ball]; linarith [hdist_y a₀ ha₀s, hδpos a₀]
    have hψy : ψE (φ y) ∈ Metric.ball (i a₀) (3 * δ a₀) := by
      refine finset_convex_mem_ball (fun a _ ↦ (φ y).nonneg a)
        (φ y).sum_supportSimplex_eq_one fun a ha ↦ ?_
      rw [Metric.mem_ball]
      calc dist (i a) (i a₀) ≤ dist (i a) (i y) + dist (i y) (i a₀) := dist_triangle _ _ _
        _ = dist (i y) (i a) + dist (i y) (i a₀) := by rw [dist_comm (i a)]
        _ < δ a + δ a₀ := add_lt_add (hdist_y a ha) (hdist_y a₀ ha₀s)
        _ ≤ δ a₀ + δ a₀ := by linarith [ha₀max a ha]
        _ < 3 * δ a₀ := by linarith [hδpos a₀]
    exact ⟨a₀, fun t ↦ convex_mem_ball hiy hψy t⟩
  have hseg_mem (q : Y × I) : seg q ∈ Ω := by
    obtain ⟨a₀, ha₀⟩ := hseg_ball q.1
    exact hball_Ω a₀ (ha₀ q.2)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hi.continuous.comp continuous_fst)).add
      ((continuous_subtype_val.comp continuous_snd).smul
        (hψE_cont.comp (φ.continuous.comp continuous_fst)))
  let H : C(Y × I, Y) :=
    ⟨fun q ↦ r ⟨seg q, hseg_mem q⟩, r.continuous.comp (Continuous.subtype_mk hseg_cont _)⟩
  refine ⟨N, hLF, φ, ψ, H, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · have h0 : seg (y, 0) = i y := by simp [seg]
    change r ⟨seg (y, 0), _⟩ = y
    rw [show (⟨seg (y, 0), hseg_mem (y, 0)⟩ : Ω) = ⟨i y, hΩsub ⟨y, rfl⟩⟩ from Subtype.ext h0, hr y]
  · have h1 : seg (y, 1) = ψE (φ y) := by simp [seg]
    change r ⟨seg (y, 1), _⟩ = r ⟨ψE (φ y), hψE_mem (φ y)⟩
    congr 1; exact Subtype.ext h1
  · obtain ⟨a₀, ha₀⟩ := hseg_ball y
    exact ⟨a₀, fun t ↦ hball_𝒰 a₀ (ha₀ t)⟩

/-! ### Section 4: Finite and locally finite relative lifting -/

/-- **Skeleton-by-skeleton relative lifting on a subdivided finite simplicial complex.** -/
private theorem exists_finiteComplex_skeletonLift
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hR : RestrictsToHomotopyEquivalences p)
    {A : Type u} {K K₀ : SimplicialComplex A} (hK : K.IsFinite) (hsub : K₀.simplices ⊆ K.simplices)
    {d : ℕ} (hdim : ∀ s ∈ K.simplices, s.card ≤ d + 1)
    {𝒱 : ℕ → Y → Set Y} (hcov : ∀ k, IsOpenCover (𝒱 k))
    (hstep : ∀ k, SetStarNullRefines (𝒱 (k + 1)) (𝒱 k))
    (H : C(Realization K, Y)) (g₀ : C(subcomplexSet K K₀, X))
    (hHsmall : ∀ s ∈ K.simplices, ∃ a, ∀ w ∈ closedSimplex K s, H w ∈ 𝒱 (d + 1) a)
    (hK₀small : ∀ (s : Finset A) (hs : s ∈ K₀.simplices), ∃ a,
      ∀ (w : Realization K) (hw : w ∈ closedSimplex K s),
        H w ∈ 𝒱 (d + 1) a ∧
          p (g₀ ⟨w, K₀.down_closed hs
            (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty⟩) ∈
            𝒱 (d + 1) a) :
    ∃ g : C(Realization K, X),
      (∀ w : subcomplexSet K K₀, g w.1 = g₀ w) ∧
      (∀ w : Realization K, ∃ c, H w ∈ 𝒱 0 c ∧ p (g w) ∈ 𝒱 0 c) := by
  -- Induction on `k ≤ d`: construct `g_k` on `subcomplexSet K ((K.skeleton k).union K₀)`.
  have hind : ∀ k : ℕ, k ≤ d →
      let Sk := (K.skeleton k).union K₀
      ∃ g : C(subcomplexSet K Sk, X),
        (∀ (w : Realization K) (hw : w ∈ subcomplexSet K K₀),
          g ⟨w, Or.inr hw⟩ = g₀ ⟨w, hw⟩) ∧
        (∀ (s : Finset A) (hs : s ∈ Sk.simplices), ∃ a,
          ∀ (w : Realization K) (hw : w ∈ closedSimplex K s),
            H w ∈ 𝒱 (d - k) a ∧
              p (g ⟨w, Sk.down_closed hs
                (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty⟩) ∈
                𝒱 (d - k) a) := by
    intro k
    induction k with
    | zero =>
      intro _
      let S0 := (K.skeleton 0).union K₀
      have hS0fin : S0.IsFinite :=
        (hK.subset fun (_ : Finset A) (hs : _ ∈ (K.skeleton 0).simplices) ↦ hs.1).union
          (hK.subset hsub)
      -- For each vertex `v` with `{v} ∈ K.simplices \ K₀.simplices`, pick a lift in `p⁻¹(𝒱 d c)`.
      have hv_lift : ∀ (v : A) (hv : {v} ∈ K.simplices), {v} ∉ K₀.simplices →
          ∃ (x : X) (c : Y), H (vertexPoint K v hv) ∈ 𝒱 d c ∧ p x ∈ 𝒱 d c := by
        intro v hv _
        obtain ⟨a, ha⟩ := hHsmall {v} hv
        have hmem_vp : vertexPoint K v hv ∈ closedSimplex K {v} := fun b hb ↦ by
          rw [vertexPoint_apply]; split_ifs with h; exact absurd (Finset.mem_singleton.2 h) hb; rfl
        obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (Nat.le_succ d) a
        have hHvc : H (vertexPoint K v hv) ∈ 𝒱 d c := hc (ha _ hmem_vp)
        let Uv : Opens Y := ⟨𝒱 d c, (hcov d c).1⟩
        obtain ⟨e, he⟩ := hR Uv
        let x : preimageOpens p Uv := e.invFun ⟨H (vertexPoint K v hv), hHvc⟩
        exact ⟨x.1, c, hHvc, x.2⟩
      let g_fun (w : subcomplexSet K S0) : X :=
        if hw : w.1 ∈ subcomplexSet K K₀ then g₀ ⟨w.1, hw⟩
        else
          have hv : w.1.supportSimplex ∈ K.simplices := w.1.supportSimplex_mem
          have hcard1 : w.1.supportSimplex.card ≤ 1 := by
            rcases w.2 with hsk | hK₀
            · exact hsk.2
            · exact absurd hK₀ hw
          let v := Classical.choose w.1.supportSimplex_nonempty
          have hv_eq : w.1.supportSimplex = {v} := by
            have hvm : v ∈ w.1.supportSimplex := Classical.choose_spec w.1.supportSimplex_nonempty
            have hsub' : ({v} : Finset A) ⊆ w.1.supportSimplex := Finset.singleton_subset_iff.2 hvm
            exact (Finset.eq_of_subset_of_card_le hsub' (by simpa using hcard1)).symm
          Classical.choose (hv_lift v (hv_eq ▸ hv) (hv_eq ▸ hw))
      -- Continuity of `g_fun`: `subcomplexSet K S0` is covered by the closed set
      -- `subcomplexSet K K₀` together with finitely many closed singletons `closedSimplex K {v}`.
      have hcont : Continuous g_fun := by
        let S0f : Finset (Finset A) := hS0fin.toFinset
        have hcovS0 : (Set.univ : Set (subcomplexSet K S0)) =
            ⋃ s ∈ S0f, Subtype.val ⁻¹' closedSimplex K s := by
          ext w; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
          exact ⟨w.1.supportSimplex, hS0fin.mem_toFinset.2 w.2,
            mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
        rw [← continuousOn_univ, hcovS0]
        refine continuousOn_biUnion_finset S0f (fun s ↦ Subtype.val ⁻¹' closedSimplex K s) g_fun
          (fun s _ ↦ (isClosed_closedSimplex K s).preimage continuous_subtype_val) fun s hs ↦ ?_
        have hsS0 : s ∈ S0.simplices := hS0fin.mem_toFinset.1 hs
        by_cases hsK₀ : s ∈ K₀.simplices
        · have hsub_s : ∀ w : subcomplexSet K S0, w.1 ∈ closedSimplex K s → w.1 ∈ subcomplexSet K K₀ :=
            fun w hw ↦ K₀.down_closed hsK₀ (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.1.supportSimplex_nonempty
          rw [continuousOn_iff_continuous_domRestrict]
          let toK₀ : C(Subtype.val ⁻¹' closedSimplex K s, subcomplexSet K K₀) :=
            ⟨fun q ↦ ⟨q.1.1, hsub_s q.1 q.2⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
          have heq : (Subtype.val ⁻¹' closedSimplex K s).domRestrict g_fun = g₀.comp toK₀ := by
            funext q
            change g_fun q.1 = g₀ ⟨q.1.1, hsub_s q.1 q.2⟩
            dsimp only [g_fun]
            split_ifs with h
            · rfl
            · exact absurd (hsub_s q.1 q.2) h
          rw [heq]
          exact (g₀.comp toK₀).continuous
        · -- `s ∈ (K.skeleton 0).simplices`, so `s = {v}` is a singleton and `closedSimplex K s` has at most 1 point.
          have hs_sk : s ∈ (K.skeleton 0).simplices := hsS0.resolve_right hsK₀
          obtain ⟨v, hv_mem⟩ := K.nonempty_of_mem hs_sk.1
          have hs_eq : s = {v} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hv_mem)
              (by simpa using hs_sk.2)).symm
          have hv_in_K : {v} ∈ K.simplices := hs_eq ▸ hs_sk.1
          have hconst : ∀ w : subcomplexSet K S0, w.1 ∈ closedSimplex K s →
              w.1 = vertexPoint K v hv_in_K := by
            intro w hw
            have hsub' : w.1.supportSimplex ⊆ {v} :=
              hs_eq ▸ mem_closedSimplex_iff_supportSimplex_subset.1 hw
            have hsup_eq : w.1.supportSimplex = {v} := by
              obtain ⟨b, hb⟩ := w.1.supportSimplex_nonempty
              have hbv : b = v := Finset.mem_singleton.1 (hsub' hb)
              exact Finset.Subset.antisymm hsub' (Finset.singleton_subset_iff.2 (hbv ▸ hb))
            apply Realization.ext; intro b
            rw [vertexPoint_apply]
            by_cases hbv : b = v
            · subst hbv; simp only [↓reduceIte]
              have := w.1.sum_supportSimplex_eq_one
              rwa [hsup_eq, Finset.sum_singleton] at this
            · simp only [hbv, ↓reduceIte]
              exact w.1.eq_zero_of_notMem_supportSimplex (by rw [hsup_eq]; simp [hbv])
          let vp : subcomplexSet K S0 := ⟨vertexPoint K v hv_in_K, by
            have hsup : (vertexPoint K v hv_in_K).supportSimplex = {v} := by
              ext b; rw [mem_supportSimplex_iff, vertexPoint_apply]
              split_ifs with h <;> simp [h]
            change (vertexPoint K v hv_in_K).supportSimplex ∈ S0.simplices
            rw [hsup, ← hs_eq]; exact hsS0⟩
          have heq : Set.EqOn g_fun (fun _ ↦ g_fun vp) (Subtype.val ⁻¹' closedSimplex K s) := by
            intro w hw
            exact congrArg g_fun (Subtype.ext (hconst w hw))
          exact continuousOn_const.congr heq
      refine ⟨⟨g_fun, hcont⟩, fun w hw ↦ ?_, fun s hs ↦ ?_⟩
      · change g_fun ⟨w, Or.inr hw⟩ = g₀ ⟨w, hw⟩
        dsimp only [g_fun]; split_ifs; rfl
      · simp only [Nat.sub_zero]
        by_cases hsK₀ : s ∈ K₀.simplices
        · obtain ⟨a, ha⟩ := hK₀small s hsK₀
          obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (Nat.le_succ d) a
          refine ⟨c, fun w hw ↦ ?_⟩
          have hwK₀ : w ∈ subcomplexSet K K₀ :=
            K₀.down_closed hsK₀ (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty
          have hg_eq : g_fun ⟨w, S0.down_closed hs (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.supportSimplex_nonempty⟩ = g₀ ⟨w, hwK₀⟩ := by
            dsimp only [g_fun]; split_ifs; rfl
          change H w ∈ 𝒱 d c ∧ p (g_fun ⟨w, _⟩) ∈ 𝒱 d c
          rw [hg_eq]
          exact ⟨hc (ha w hw).1, hc (ha w hw).2⟩
        · have hs_sk : s ∈ (K.skeleton 0).simplices := hs.resolve_right hsK₀
          obtain ⟨v, hv_mem⟩ := K.nonempty_of_mem hs_sk.1
          have hs_eq : s = {v} :=
            (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.2 hv_mem)
              (by simpa using hs_sk.2)).symm
          have hv_in_K : {v} ∈ K.simplices := hs_eq ▸ hs_sk.1
          have hv_notK₀ : {v} ∉ K₀.simplices := hs_eq ▸ hsK₀
          obtain ⟨c, hHc, hpc⟩ := Classical.choose_spec (hv_lift v hv_in_K hv_notK₀)
          refine ⟨c, fun w hw ↦ ?_⟩
          have hw_eq : w = vertexPoint K v hv_in_K := by
            have hsub' : w.supportSimplex ⊆ {v} :=
              hs_eq ▸ mem_closedSimplex_iff_supportSimplex_subset.1 hw
            have hsup_eq : w.supportSimplex = {v} := by
              obtain ⟨b, hb⟩ := w.supportSimplex_nonempty
              have hbv : b = v := Finset.mem_singleton.1 (hsub' hb)
              exact Finset.Subset.antisymm hsub' (Finset.singleton_subset_iff.2 (hbv ▸ hb))
            apply Realization.ext; intro b
            rw [vertexPoint_apply]
            by_cases hbv : b = v
            · subst hbv; simp only [↓reduceIte]
              have := w.sum_supportSimplex_eq_one
              rwa [hsup_eq, Finset.sum_singleton] at this
            · simp only [hbv, ↓reduceIte]
              exact w.eq_zero_of_notMem_supportSimplex (by rw [hsup_eq]; simp [hbv])
          have hsup_vp : (vertexPoint K v hv_in_K).supportSimplex = {v} := by
            ext b; rw [mem_supportSimplex_iff, vertexPoint_apply]
            split_ifs with h <;> simp [h]
          have hw_notK₀ : w ∉ subcomplexSet K K₀ := by
            change w.supportSimplex ∉ K₀.simplices
            rw [hw_eq, hsup_vp]; exact hv_notK₀
          have hg_eq : g_fun ⟨w, S0.down_closed hs (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.supportSimplex_nonempty⟩ = Classical.choose (hv_lift v hv_in_K hv_notK₀) := by
            dsimp only [g_fun]; split_ifs
            have hv' : Classical.choose w.supportSimplex_nonempty = v := by
              let a := Classical.choose w.supportSimplex_nonempty
              have ha : a ∈ w.supportSimplex := Classical.choose_spec w.supportSimplex_nonempty
              rw [hw_eq, hsup_vp, Finset.mem_singleton] at ha
              exact ha
            have hchoose_eq : ∀ (v' : A) (hvK' : {v'} ∈ K.simplices) (hvNot' : {v'} ∉ K₀.simplices),
                v' = v → Classical.choose (hv_lift v' hvK' hvNot') =
                  Classical.choose (hv_lift v hv_in_K hv_notK₀) := by
              rintro _ _ _ rfl; rfl
            exact hchoose_eq _ (hv' ▸ hv_in_K) (hv' ▸ hv_notK₀) hv'
          change H w ∈ 𝒱 d c ∧ p (g_fun ⟨w, _⟩) ∈ 𝒱 d c
          rw [hg_eq, hw_eq]
          exact ⟨hHc, hpc⟩
    | succ k ih =>
      intro hkd
      have hk_le : k ≤ d := Nat.le_of_succ_le hkd
      let Sk := (K.skeleton k).union K₀
      let Sk1 := (K.skeleton (k + 1)).union K₀
      have hSk_sub_Sk1 : Sk.simplices ⊆ Sk1.simplices := fun s hs ↦
        hs.elim (fun h ↦ Or.inl ⟨h.1, h.2.trans (Nat.le_succ _)⟩) Or.inr
      obtain ⟨gk, hgk_ext, hgk_small⟩ := ih hk_le
      have hdk_eq : d - k = (d - (k + 1)) + 1 := by omega
      -- For every new `(k + 1)`-simplex `s ∈ K.simplices \ K₀.simplices` with `s.card = k + 2`,
      -- construct an extension `g_s : C(closedSimplex K s, X)` landing in `p⁻¹(𝒱 (d - (k + 1)) c)`.
      have hfill : ∀ (s : Finset A) (_hsK : s ∈ K.simplices) (_hsNot : s ∉ K₀.simplices)
          (hscard : s.card = k + 2),
          ∃ (c : Y) (gs : C(closedSimplex K s, X)),
            (∀ w (hw : w ∈ closedSimplexBoundary K s),
              gs ⟨w, hw.1⟩ = gk ⟨w, Or.inl ⟨w.supportSimplex_mem, by
                obtain ⟨v, hvs, hvz⟩ := hw.2
                have hsub' : w.supportSimplex ⊆ s.erase v := by
                  intro b hb
                  refine Finset.mem_erase.2 ⟨fun hbv ↦ ?_, mem_closedSimplex_iff_supportSimplex_subset.1 hw.1 hb⟩
                  exact (w.mem_supportSimplex_iff b).1 hb (hbv ▸ hvz)
                have hlt := (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem hvs)
                omega⟩⟩) ∧
            (∀ w : closedSimplex K s, H w.1 ∈ 𝒱 (d - (k + 1)) c ∧ p (gs w) ∈ 𝒱 (d - (k + 1)) c) := by
        intro s hsK _ hscard
        obtain ⟨a₀, ha₀⟩ := hHsmall s hsK
        obtain ⟨a₀', ha₀'⟩ := chain_refines_of_le hcov hstep (by omega : d - k ≤ d + 1) a₀
        have hstep_s := hstep (d - (k + 1))
        rw [← hdk_eq] at hstep_s
        obtain ⟨W, c, hWnull, hWstar⟩ := hstep_s a₀'
        have hWsub : W.1 ⊆ 𝒱 (d - (k + 1)) c := hWnull.1
        have hH_in_W : ∀ w ∈ closedSimplex K s, H w ∈ W.1 := fun w hw ↦
          hWstar a₀' ⟨a₀', (hcov (d - k) a₀').2, (hcov (d - k) a₀').2⟩ (ha₀' (ha₀ w hw))
        -- Every boundary point `w ∈ closedSimplexBoundary K s` maps under `p ∘ gk` into `W.1`.
        have hbdry_in_Sk : ∀ w ∈ closedSimplexBoundary K s, w ∈ subcomplexSet K Sk := fun w hw ↦ by
          obtain ⟨v, hvs, hvz⟩ := hw.2
          have hsub' : w.supportSimplex ⊆ s.erase v := fun b hb ↦
            Finset.mem_erase.2 ⟨fun hbv ↦ (w.mem_supportSimplex_iff b).1 hb (hbv ▸ hvz),
              mem_closedSimplex_iff_supportSimplex_subset.1 hw.1 hb⟩
          have hlt := (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem hvs)
          exact Or.inl ⟨w.supportSimplex_mem, by omega⟩
        have hbdry_pW : ∀ w (hw : w ∈ closedSimplexBoundary K s),
            p (gk ⟨w, hbdry_in_Sk w hw⟩) ∈ W.1 := by
          intro w hw
          have ht_sk : w.supportSimplex ∈ Sk.simplices := hbdry_in_Sk w hw
          obtain ⟨at_, hat⟩ := hgk_small w.supportSimplex ht_sk
          have hw_in_t : w ∈ closedSimplex K w.supportSimplex :=
            mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl
          have hHw_t : H w ∈ 𝒱 (d - k) at_ := (hat w hw_in_t).1
          have hHw_s : H w ∈ 𝒱 (d - k) a₀' := ha₀' (ha₀ w hw.1)
          have hpg_t : p (gk ⟨w, hbdry_in_Sk w hw⟩) ∈ 𝒱 (d - k) at_ := (hat w hw_in_t).2
          exact hWstar at_ ⟨H w, hHw_t, hHw_s⟩ hpg_t
        -- Pull back the null-homotopy `W ↪ 𝒱 (d - (k + 1)) c` along `p` via `hR`.
        let Uc : Opens Y := ⟨𝒱 (d - (k + 1)) c, (hcov (d - (k + 1)) c).1⟩
        have hXnull := nullHomotopic_preimage_of_isHomotopyEquivalence (p := p) (V := W) (W := Uc)
          hWnull (hR Uc)
        obtain ⟨_, x₀, HX, hHX0, hHX1⟩ := hXnull
        let g_bdry : C(closedSimplexBoundary K s, preimageOpens p Uc) :=
          ⟨fun u ↦ ⟨gk ⟨u.1, hbdry_in_Sk u.1 u.2⟩, hWsub (hbdry_pW u.1 u.2)⟩,
            Continuous.subtype_mk (gk.continuous.comp
              (Continuous.subtype_mk continuous_subtype_val _)) _⟩
        let Hcone : C(closedSimplexBoundary K s × I, preimageOpens p Uc) :=
          ⟨fun q ↦ HX (⟨gk ⟨q.1.1, hbdry_in_Sk q.1.1 q.1.2⟩, hbdry_pW q.1.1 q.1.2⟩, q.2),
            HX.continuous.comp
              ((Continuous.subtype_mk (gk.continuous.comp
                (Continuous.subtype_mk (continuous_subtype_val.comp continuous_fst) _)) _).prodMk
                continuous_snd)⟩
        obtain ⟨gs_sub, hgs_bdry, _⟩ := extend_from_closedSimplexBoundary_of_nullHomotopic K hsK
          (by omega) g_bdry x₀ Hcone
          (fun u ↦ by
            change HX (⟨gk ⟨u.1, hbdry_in_Sk u.1 u.2⟩, hbdry_pW u.1 u.2⟩, 0) = g_bdry u
            rw [hHX0]; rfl)
          (fun u ↦ hHX1 _)
        let gs : C(closedSimplex K s, X) :=
          ⟨fun w ↦ (gs_sub w).1, continuous_subtype_val.comp gs_sub.continuous⟩
        refine ⟨c, gs, fun w hw ↦ ?_, fun w ↦ ⟨hWsub (hH_in_W w.1 w.2), (gs_sub w).2⟩⟩
        exact congrArg Subtype.val (hgs_bdry w hw)
      -- Assemble `g_{k+1}` on `subcomplexSet K Sk1`.
      let g_fun (w : subcomplexSet K Sk1) : X :=
        if hw : w.1 ∈ subcomplexSet K Sk then gk ⟨w.1, hw⟩
        else
          have hsK : w.1.supportSimplex ∈ K.simplices := w.1.supportSimplex_mem
          have hsNotK₀ : w.1.supportSimplex ∉ K₀.simplices := fun h ↦ hw (Or.inr h)
          have hscard : w.1.supportSimplex.card = k + 2 := by
            have hle : w.1.supportSimplex.card ≤ k + 2 := by
              rcases w.2 with h | h
              · exact h.2
              · exact absurd h hsNotK₀
            have hgt : ¬(w.1.supportSimplex.card ≤ k + 1) := fun h ↦ hw (Or.inl ⟨hsK, h⟩)
            omega
          let gs := Classical.choose (Classical.choose_spec (hfill w.1.supportSimplex hsK hsNotK₀ hscard))
          gs ⟨w.1, mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
      have hSk1_fin : Sk1.IsFinite :=
        (hK.subset fun (_ : Finset A) (hs : _ ∈ (K.skeleton (k + 1)).simplices) ↦ hs.1).union
          (hK.subset hsub)
      have hcont : Continuous g_fun := by
        let Sk1f : Finset (Finset A) := hSk1_fin.toFinset
        have hcovSk1 : (Set.univ : Set (subcomplexSet K Sk1)) =
            ⋃ s ∈ Sk1f, Subtype.val ⁻¹' closedSimplex K s := by
          ext w; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, true_iff]
          exact ⟨w.1.supportSimplex, hSk1_fin.mem_toFinset.2 w.2,
            mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl⟩
        rw [← continuousOn_univ, hcovSk1]
        refine continuousOn_biUnion_finset Sk1f (fun s ↦ Subtype.val ⁻¹' closedSimplex K s) g_fun
          (fun s _ ↦ (isClosed_closedSimplex K s).preimage continuous_subtype_val) fun s hs ↦ ?_
        have hsSk1 : s ∈ Sk1.simplices := hSk1_fin.mem_toFinset.1 hs
        by_cases hsSk : s ∈ Sk.simplices
        · have hsub_s : ∀ w : subcomplexSet K Sk1, w.1 ∈ closedSimplex K s → w.1 ∈ subcomplexSet K Sk :=
            fun w hw ↦ Sk.down_closed hsSk (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.1.supportSimplex_nonempty
          rw [continuousOn_iff_continuous_domRestrict]
          let toSk : C(Subtype.val ⁻¹' closedSimplex K s, subcomplexSet K Sk) :=
            ⟨fun q ↦ ⟨q.1.1, hsub_s q.1 q.2⟩,
              Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
          have heq : (Subtype.val ⁻¹' closedSimplex K s).domRestrict g_fun = gk.comp toSk := by
            funext q
            change g_fun q.1 = gk ⟨q.1.1, hsub_s q.1 q.2⟩
            dsimp only [g_fun]; split_ifs with h
            · rfl
            · exact absurd (hsub_s q.1 q.2) h
          rw [heq]
          exact (gk.comp toSk).continuous
        · have hsNotK₀ : s ∉ K₀.simplices := fun h ↦ hsSk (Or.inr h)
          have hsK : s ∈ K.simplices := (hsSk1.resolve_right hsNotK₀).1
          have hscard : s.card = k + 2 := by
            have hle : s.card ≤ k + 2 := (hsSk1.resolve_right hsNotK₀).2
            have hgt : ¬(s.card ≤ k + 1) := fun h ↦ hsSk (Or.inl ⟨hsK, h⟩)
            omega
          let gs := Classical.choose (Classical.choose_spec (hfill s hsK hsNotK₀ hscard))
          have hgs_spec := Classical.choose_spec (Classical.choose_spec (hfill s hsK hsNotK₀ hscard))
          rw [continuousOn_iff_continuous_domRestrict]
          let toS : C((Subtype.val : subcomplexSet K Sk1 → Realization K) ⁻¹' closedSimplex K s,
              closedSimplex K s) :=
            ⟨fun q ↦ ⟨q.1.1, q.2⟩, Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
          have heq : (Subtype.val ⁻¹' closedSimplex K s).domRestrict g_fun = gs.comp toS := by
            funext q
            change g_fun q.1 = gs ⟨q.1.1, q.2⟩
            by_cases hbdry : q.1.1 ∈ closedSimplexBoundary K s
            · have hqSk : q.1.1 ∈ subcomplexSet K Sk := by
                obtain ⟨v, hvs, hvz⟩ := hbdry.2
                have hsub' : q.1.1.supportSimplex ⊆ s.erase v := fun b hb ↦
                  Finset.mem_erase.2 ⟨fun hbv ↦ (q.1.1.mem_supportSimplex_iff b).1 hb (hbv ▸ hvz),
                    mem_closedSimplex_iff_supportSimplex_subset.1 q.2 hb⟩
                have hlt := (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem hvs)
                exact Or.inl ⟨q.1.1.supportSimplex_mem, by omega⟩
              dsimp only [g_fun]; split_ifs
              exact (hgs_spec.1 q.1.1 hbdry).symm
            · have hsup_eq : q.1.1.supportSimplex = s := by
                refine Finset.Subset.antisymm (mem_closedSimplex_iff_supportSimplex_subset.1 q.2)
                  fun a ha ↦ ?_
                rw [mem_supportSimplex_iff]
                intro hz; exact hbdry ⟨q.2, a, ha, hz⟩
              have hqNotSk : q.1.1 ∉ subcomplexSet K Sk := by
                change q.1.1.supportSimplex ∉ Sk.simplices
                rw [hsup_eq]; exact hsSk
              dsimp only [g_fun]; split_ifs
              have hEqFn : ∀ (t : Finset A) (htK : t ∈ K.simplices) (htNot : t ∉ K₀.simplices)
                  (htc : t.card = k + 2) (hteq : t = s) (hw : q.1.1 ∈ closedSimplex K t),
                  (Classical.choose (Classical.choose_spec (hfill t htK htNot htc))) ⟨q.1.1, hw⟩ =
                    gs ⟨q.1.1, q.2⟩ := by
                intro t htK htNot htc hteq hw; subst hteq; rfl
              exact hEqFn q.1.1.supportSimplex (hsup_eq.symm ▸ hsK) (hsup_eq.symm ▸ hsNotK₀)
                (hsup_eq.symm ▸ hscard) hsup_eq (mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl)
          rw [heq]
          exact (gs.comp toS).continuous
      refine ⟨⟨g_fun, hcont⟩, fun w hw ↦ ?_, fun s hs ↦ ?_⟩
      · have hwSk : w ∈ subcomplexSet K Sk := Or.inr hw
        change g_fun ⟨w, Or.inr hw⟩ = g₀ ⟨w, hw⟩
        dsimp only [g_fun]; split_ifs
        exact hgk_ext w hw
      · by_cases hsSk : s ∈ Sk.simplices
        · obtain ⟨a, ha⟩ := hgk_small s hsSk
          obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (by omega : d - (k + 1) ≤ d - k) a
          refine ⟨c, fun w hw ↦ ?_⟩
          have hwSk : w ∈ subcomplexSet K Sk :=
            Sk.down_closed hsSk (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty
          have hg_eq : g_fun ⟨w, Sk1.down_closed hs (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.supportSimplex_nonempty⟩ = gk ⟨w, hwSk⟩ := by
            dsimp only [g_fun]; split_ifs; rfl
          change H w ∈ 𝒱 (d - (k + 1)) c ∧ p (g_fun ⟨w, _⟩) ∈ 𝒱 (d - (k + 1)) c
          rw [hg_eq]
          exact ⟨hc (ha w hw).1, hc (ha w hw).2⟩
        · have hsNotK₀ : s ∉ K₀.simplices := fun h ↦ hsSk (Or.inr h)
          have hsK : s ∈ K.simplices := (hs.resolve_right hsNotK₀).1
          have hscard : s.card = k + 2 := by
            have hle : s.card ≤ k + 2 := (hs.resolve_right hsNotK₀).2
            have hgt : ¬(s.card ≤ k + 1) := fun h ↦ hsSk (Or.inl ⟨hsK, h⟩)
            omega
          let c := Classical.choose (hfill s hsK hsNotK₀ hscard)
          let gs := Classical.choose (Classical.choose_spec (hfill s hsK hsNotK₀ hscard))
          have hgs_spec := Classical.choose_spec (Classical.choose_spec (hfill s hsK hsNotK₀ hscard))
          refine ⟨c, fun w hw ↦ ?_⟩
          have hg_eq : g_fun ⟨w, Sk1.down_closed hs (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
              w.supportSimplex_nonempty⟩ = gs ⟨w, hw⟩ := by
            by_cases hbdry : w ∈ closedSimplexBoundary K s
            · have hwSk : w ∈ subcomplexSet K Sk := by
                obtain ⟨v, hvs, hvz⟩ := hbdry.2
                have hsub' : w.supportSimplex ⊆ s.erase v := fun b hb ↦
                  Finset.mem_erase.2 ⟨fun hbv ↦ (w.mem_supportSimplex_iff b).1 hb (hbv ▸ hvz),
                    mem_closedSimplex_iff_supportSimplex_subset.1 hw hb⟩
                have hlt := (Finset.card_le_card hsub').trans_lt (Finset.card_erase_lt_of_mem hvs)
                exact Or.inl ⟨w.supportSimplex_mem, by omega⟩
              dsimp only [g_fun]; split_ifs
              exact (hgs_spec.1 w hbdry).symm
            · have hsup_eq : w.supportSimplex = s := by
                refine Finset.Subset.antisymm (mem_closedSimplex_iff_supportSimplex_subset.1 hw)
                  fun a ha ↦ ?_
                rw [mem_supportSimplex_iff]
                intro hz; exact hbdry ⟨hw, a, ha, hz⟩
              have hwNotSk : w ∉ subcomplexSet K Sk := by
                change w.supportSimplex ∉ Sk.simplices; rw [hsup_eq]; exact hsSk
              dsimp only [g_fun]; split_ifs
              have hEqFn : ∀ (t : Finset A) (htK : t ∈ K.simplices) (htNot : t ∉ K₀.simplices)
                  (htc : t.card = k + 2) (hteq : t = s) (hwt : w ∈ closedSimplex K t),
                  (Classical.choose (Classical.choose_spec (hfill t htK htNot htc))) ⟨w, hwt⟩ =
                    gs ⟨w, hw⟩ := by
                intro t htK htNot htc hteq hwt; subst hteq; rfl
              exact hEqFn w.supportSimplex (hsup_eq.symm ▸ hsK) (hsup_eq.symm ▸ hsNotK₀)
                (hsup_eq.symm ▸ hscard) hsup_eq (mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl)
          change H w ∈ 𝒱 (d - (k + 1)) c ∧ p (g_fun ⟨w, _⟩) ∈ 𝒱 (d - (k + 1)) c
          rw [hg_eq]
          exact hgs_spec.2 ⟨w, hw⟩
  obtain ⟨gd, hgd_ext, hgd_small⟩ := hind d le_rfl
  have hall : ∀ w : Realization K, w ∈ subcomplexSet K ((K.skeleton d).union K₀) :=
    fun w ↦ Or.inl ⟨w.supportSimplex_mem, hdim w.supportSimplex w.supportSimplex_mem⟩
  let g : C(Realization K, X) :=
    ⟨fun w ↦ gd ⟨w, hall w⟩, gd.continuous.comp (Continuous.subtype_mk continuous_id _)⟩
  refine ⟨g, fun w ↦ hgd_ext w.1 w.2, fun w ↦ ?_⟩
  have hmem_sk : w.supportSimplex ∈ ((K.skeleton d).union K₀).simplices := hall w
  obtain ⟨c, hc⟩ := hgd_small w.supportSimplex hmem_sk
  have h0 := hc w (mem_closedSimplex_iff_supportSimplex_subset.2 Subset.rfl)
  simp only [Nat.sub_self] at h0
  exact ⟨c, h0.1, h0.2⟩

/-- **Relative lifting on a finite simplicial complex** via barycentric subdivision, Lebesgue number,
and skeleton-by-skeleton lifting. -/
private theorem exists_finiteComplex_relativeLift
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {p : C(X, Y)} (hR : RestrictsToHomotopyEquivalences p)
    {A : Type u} {K K₀ : SimplicialComplex A} (hK : K.IsFinite) (hsub : K₀.simplices ⊆ K.simplices)
    {d : ℕ} (hdim : ∀ s ∈ K.simplices, s.card ≤ d + 1)
    {𝒱 : ℕ → Y → Set Y} (hcov : ∀ k, IsOpenCover (𝒱 k))
    (hstep : ∀ k, SetStarNullRefines (𝒱 (k + 1)) (𝒱 k))
    (H : C(Realization K, Y)) (g₀ : C(subcomplexSet K K₀, X))
    (hK₀close : ∀ w : subcomplexSet K K₀, ∃ a, H w.1 ∈ 𝒱 (d + 2) a ∧ p (g₀ w) ∈ 𝒱 (d + 2) a) :
    ∃ g : C(Realization K, X),
      (∀ w : subcomplexSet K K₀, g w.1 = g₀ w) ∧
      (∀ w : Realization K, ∃ c, H w ∈ 𝒱 0 c ∧ p (g w) ∈ 𝒱 0 c) := by
  -- Embed `Realization K` homeomorphically into `V → ℝ` (`V` finite, normed via sup norm).
  let V : Finset A := (K.vertices_finite_of_isFinite hK).toFinset
  let toVec : Realization K → (V → ℝ) := fun w v ↦ w.1 v.1
  have htoVec_cont : Continuous toVec := continuous_pi fun v ↦ continuous_apply v.1
  have htoVec_inj : Function.Injective toVec := by
    intro w₁ w₂ heq
    apply Realization.ext; intro a
    by_cases ha : a ∈ V
    · exact congrFun heq ⟨a, ha⟩
    · have hnotV : a ∉ K.vertices := fun hv ↦ ha ((K.vertices_finite_of_isFinite hK).mem_toFinset.2 hv)
      rw [w₁.eq_zero_of_notMem_supportSimplex fun h ↦ hnotV (K.mem_vertices_of_mem w₁.supportSimplex_mem h),
          w₂.eq_zero_of_notMem_supportSimplex fun h ↦ hnotV (K.mem_vertices_of_mem w₂.supportSimplex_mem h)]
  have : CompactSpace (Realization K) := compactSpace_of_isFinite hK
  have htoVec_emb : IsEmbedding toVec := by
    let hhomeo := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective toVec htoVec_inj)
      (Continuous.subtype_mk htoVec_cont _)
    exact IsEmbedding.subtypeVal.comp hhomeo.isEmbedding
  -- Lebesgue number `ε₁ > 0` for `{ H ⁻¹' 𝒱 (d + 2) a }` on compact `toVec '' univ`.
  have hOpen1 (a : Y) : ∃ U : Set (V → ℝ), IsOpen U ∧ toVec ⁻¹' U = H ⁻¹' 𝒱 (d + 2) a :=
    htoVec_emb.isInducing.isOpen_iff.1 ((hcov (d + 2) a).1.preimage H.continuous)
  choose U₁ hU₁open hU₁pre using hOpen1
  have hcov1 : Set.range toVec ⊆ ⋃ a : Y, U₁ a := by
    rintro _ ⟨w, rfl⟩
    refine Set.mem_iUnion.2 ⟨H w, ?_⟩
    change w ∈ toVec ⁻¹' U₁ (H w)
    rw [hU₁pre]; exact (hcov (d + 2) (H w)).2
  obtain ⟨ε₁, hε₁pos, hε₁⟩ := lebesgue_number_lemma_of_metric (isCompact_range htoVec_cont) hU₁open hcov1
  -- Lebesgue number `ε₂ > 0` for `{ (p ∘ g₀) ⁻¹' 𝒱 (d + 2) a }` on compact `toVec '' subcomplexSet K K₀`.
  have hK₀_closed : IsClosed (subcomplexSet K K₀) :=
    isClosed_subcomplexSet_of_isLocallyFinite hK.isLocallyFinite
  have hK₀_comp : IsCompact (subcomplexSet K K₀) := hK₀_closed.isCompact
  have hOpen2 (a : Y) : ∃ U : Set (V → ℝ), IsOpen U ∧
      (toVec ∘ Subtype.val) ⁻¹' U = (p.comp g₀) ⁻¹' 𝒱 (d + 2) a :=
    (htoVec_emb.comp IsEmbedding.subtypeVal).isInducing.isOpen_iff.1
      ((hcov (d + 2) a).1.preimage (p.comp g₀).continuous)
  choose U₂ hU₂open hU₂pre using hOpen2
  have hcov2 : toVec '' subcomplexSet K K₀ ⊆ ⋃ a : Y, U₂ a := by
    rintro _ ⟨w, hw, rfl⟩
    refine Set.mem_iUnion.2 ⟨p (g₀ ⟨w, hw⟩), ?_⟩
    change (⟨w, hw⟩ : subcomplexSet K K₀) ∈ (toVec ∘ Subtype.val) ⁻¹' U₂ (p (g₀ ⟨w, hw⟩))
    rw [hU₂pre]; exact (hcov (d + 2) (p (g₀ ⟨w, hw⟩))).2
  obtain ⟨ε₂, hε₂pos, hε₂⟩ :=
    lebesgue_number_lemma_of_metric (hK₀_comp.image htoVec_cont) hU₂open hcov2
  let ε : ℝ := min ε₁ ε₂
  have hεpos : 0 < ε := lt_min hε₁pos hε₂pos
  -- Subdivide `(K, K₀)` until every simplex has coordinate diameter `< ε`.
  obtain ⟨B, K', K₀', e, hK'fin, hsub', hdim', hK₀', hmesh⟩ :=
    exists_subdivision_with_small_mesh hK hsub hdim hεpos
  let H' : C(Realization K', Y) := H.comp ⟨e, e.continuous⟩
  let eK₀ : C(subcomplexSet K' K₀', subcomplexSet K K₀) :=
    ⟨fun w ↦ ⟨e w.1, (hK₀' w.1).2 w.2⟩,
      Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _⟩
  let g₀' : C(subcomplexSet K' K₀', X) := g₀.comp eK₀
  have hdist_lt : ∀ {s : Finset B} (_hs : s ∈ K'.simplices) {w₁ w₂ : Realization K'},
      w₁ ∈ closedSimplex K' s → w₂ ∈ closedSimplex K' s → dist (toVec (e w₁)) (toVec (e w₂)) < ε := by
    intro s hs w₁ w₂ hw₁ hw₂
    rw [dist_eq_norm]
    exact (pi_norm_lt_iff hεpos).2 fun v ↦ by
      simpa [Real.norm_eq_abs, toVec] using hmesh s hs w₁ hw₁ w₂ hw₂ v.1
  have hH'small : ∀ s ∈ K'.simplices, ∃ a, ∀ w ∈ closedSimplex K' s, H' w ∈ 𝒱 (d + 1) a := by
    intro s hs
    obtain ⟨b₀, hb₀⟩ := K'.nonempty_of_mem hs
    let w₀ : Realization K' := vertexPoint K' b₀ (K'.mem_vertices_of_mem hs hb₀)
    have hw₀ : w₀ ∈ closedSimplex K' s := fun b hb ↦ by
      rw [vertexPoint_apply]; split_ifs with h; exact absurd (h ▸ hb₀) hb; rfl
    obtain ⟨a, ha⟩ := hε₁ (toVec (e w₀)) ⟨e w₀, rfl⟩
    obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (Nat.le_succ (d + 1)) a
    refine ⟨c, fun w hw ↦ hc ?_⟩
    have hball : toVec (e w) ∈ Metric.ball (toVec (e w₀)) ε₁ :=
      (hdist_lt hs hw hw₀).trans_le (min_le_left _ _)
    have hU : toVec (e w) ∈ U₁ a := ha hball
    change e w ∈ toVec ⁻¹' U₁ a at hU
    rw [hU₁pre] at hU
    exact hU
  have hK₀'small : ∀ (s : Finset B) (hsK₀' : s ∈ K₀'.simplices), ∃ a,
      ∀ (w : Realization K') (hw : w ∈ closedSimplex K' s),
        H' w ∈ 𝒱 (d + 1) a ∧
          p (g₀' ⟨w, K₀'.down_closed hsK₀'
            (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty⟩) ∈
            𝒱 (d + 1) a := by
    intro s hsK₀'
    have hsK' : s ∈ K'.simplices := hsub' hsK₀'
    obtain ⟨b₀, hb₀⟩ := K'.nonempty_of_mem hsK'
    let w₀ : Realization K' := vertexPoint K' b₀ (K'.mem_vertices_of_mem hsK' hb₀)
    have hw₀ : w₀ ∈ closedSimplex K' s := fun b hb ↦ by
      rw [vertexPoint_apply]; split_ifs with h; exact absurd (h ▸ hb₀) hb; rfl
    have hw₀K₀' : w₀ ∈ subcomplexSet K' K₀' :=
      K₀'.down_closed hsK₀' (mem_closedSimplex_iff_supportSimplex_subset.1 hw₀) w₀.supportSimplex_nonempty
    have hew₀K₀ : e w₀ ∈ subcomplexSet K K₀ := (hK₀' w₀).2 hw₀K₀'
    obtain ⟨aH, haH⟩ := hε₁ (toVec (e w₀)) ⟨e w₀, rfl⟩
    obtain ⟨aG, haG⟩ := hε₂ (toVec (e w₀)) ⟨e w₀, hew₀K₀, rfl⟩
    obtain ⟨aC, haCH, haCG⟩ := hK₀close ⟨e w₀, hew₀K₀⟩
    obtain ⟨W, c, ⟨hWsub, _⟩, hWstar⟩ := hstep (d + 1) aC
    have hHw₀_in : H' w₀ ∈ 𝒱 (d + 2) aH := by
      have hU : toVec (e w₀) ∈ U₁ aH := haH (Metric.mem_ball_self hε₁pos)
      change e w₀ ∈ toVec ⁻¹' U₁ aH at hU; rw [hU₁pre] at hU; exact hU
    have hGw₀_in : p (g₀' ⟨w₀, hw₀K₀'⟩) ∈ 𝒱 (d + 2) aG := by
      have hU : toVec (e w₀) ∈ U₂ aG := haG (Metric.mem_ball_self hε₂pos)
      change (⟨e w₀, hew₀K₀⟩ : subcomplexSet K K₀) ∈ (toVec ∘ Subtype.val) ⁻¹' U₂ aG at hU
      rw [hU₂pre] at hU; exact hU
    refine ⟨c, fun w hw ↦ ⟨?_, ?_⟩⟩
    · have hHw : H' w ∈ 𝒱 (d + 2) aH := by
        have hU : toVec (e w) ∈ U₁ aH := haH ((hdist_lt hsK' hw hw₀).trans_le (min_le_left _ _))
        change e w ∈ toVec ⁻¹' U₁ aH at hU; rw [hU₁pre] at hU; exact hU
      exact hWsub (hWstar aH ⟨H' w₀, hHw₀_in, haCH⟩ hHw)
    · have hwK₀' : w ∈ subcomplexSet K' K₀' :=
        K₀'.down_closed hsK₀' (mem_closedSimplex_iff_supportSimplex_subset.1 hw) w.supportSimplex_nonempty
      have hGw : p (g₀' ⟨w, hwK₀'⟩) ∈ 𝒱 (d + 2) aG := by
        have hU : toVec (e w) ∈ U₂ aG := haG ((hdist_lt hsK' hw hw₀).trans_le (min_le_right _ _))
        change (⟨e w, (hK₀' w).2 hwK₀'⟩ : subcomplexSet K K₀) ∈ (toVec ∘ Subtype.val) ⁻¹' U₂ aG at hU
        rw [hU₂pre] at hU; exact hU
      exact hWsub (hWstar aG ⟨p (g₀' ⟨w₀, hw₀K₀'⟩), hGw₀_in, haCG⟩ hGw)
  obtain ⟨g', hg'ext, hg'close⟩ :=
    exists_finiteComplex_skeletonLift hR hK'fin hsub' hdim' hcov hstep H' g₀' hH'small hK₀'small
  let g : C(Realization K, X) := g'.comp ⟨e.symm, e.symm.continuous⟩
  refine ⟨g, fun w ↦ ?_, fun w ↦ ?_⟩
  · have hmem' : e.symm w.1 ∈ subcomplexSet K' K₀' := (hK₀' (e.symm w.1)).1 (by simp [w.2])
    change g' (e.symm w.1) = g₀ w
    rw [hg'ext ⟨e.symm w.1, hmem'⟩]
    change g₀ ⟨e (e.symm w.1), _⟩ = g₀ w
    congr 1; exact Subtype.ext (e.apply_symm_apply w.1)
  · obtain ⟨c, hHc, hpc⟩ := hg'close (e.symm w)
    refine ⟨c, ?_, hpc⟩
    simpa [H'] using hHc

/-- **Relative lifting on an arbitrary locally finite simplicial complex** (possibly non-compact
and of unbounded local dimension) via even-odd graph-distance shells. -/
private theorem exists_locallyFiniteComplex_relativeLift
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsNormedNeighborhoodRetract Y)
    {p : C(X, Y)} (hR : RestrictsToHomotopyEquivalences p)
    {A : Type u} {N K₀ : SimplicialComplex A} (hLF : N.IsLocallyFinite)
    (_hsub : K₀.simplices ⊆ N.simplices)
    (H : C(Realization N, Y)) (g₀ : C(subcomplexSet N K₀, X))
    (hg₀_eq : ∀ w : subcomplexSet N K₀, p (g₀ w) = H w.1)
    {𝒰 : Y → Set Y} (h𝒰 : IsOpenCover 𝒰) :
    ∃ g : C(Realization N, X),
      (∀ w : subcomplexSet N K₀, g w.1 = g₀ w) ∧
      (∀ w : Realization N, ∃ c, H w ∈ 𝒰 c ∧ p (g w) ∈ 𝒰 c) := by
  obtain ⟨𝒱, h𝒱0, hcov, hstep⟩ := exists_setStarNullChain hY h𝒰
  -- Dimension of the finite bridge `bridgeComplex N v₀ n`.
  let bDim (v₀ : A) (n : ℕ) : ℕ :=
    (bridgeComplex_isFinite hLF v₀ n).toFinset.sup (fun s ↦ s.card - 1)
  have hbDim_le (v₀ : A) (n : ℕ) : ∀ s ∈ (bridgeComplex N v₀ n).simplices, s.card ≤ bDim v₀ n + 1 := by
    intro s hs
    have hle : s.card - 1 ≤ bDim v₀ n :=
      Finset.le_sup (f := fun t : Finset A ↦ t.card - 1) ((bridgeComplex_isFinite hLF v₀ n).mem_toFinset.2 hs)
    have hpos : 1 ≤ s.card := Finset.card_pos.2 (N.nonempty_of_mem hs.1)
    omega
  have hsDim_le (v₀ : A) (n : ℕ) : ∀ s ∈ (shellComplex N v₀ n).simplices, s.card ≤ bDim v₀ n + 1 :=
    fun s hs ↦ hbDim_le v₀ n s ⟨hs.1, fun a ha ↦ Or.inl (hs.2 a ha)⟩
  let sDepth (v₀ : A) : ℕ → ℕ
    | 0 => bDim v₀ 0 + 2
    | m + 1 => max (bDim v₀ m) (bDim v₀ (m + 1)) + 2
  have hbDim_le_sDepth_left (v₀ : A) (n : ℕ) : bDim v₀ n + 2 ≤ sDepth v₀ n := by
    cases n with
    | zero => exact le_rfl
    | succ m => exact Nat.add_le_add_right (le_max_right _ _) 2
  have hbDim_le_sDepth_right (v₀ : A) (n : ℕ) : bDim v₀ n + 2 ≤ sDepth v₀ (n + 1) :=
    Nat.add_le_add_right (le_max_left _ _) 2
  -- Stage A: fill every finite shell `shellComplex N v₀ n` at depth `sDepth v₀ n`.
  have hStageA (v₀ : A) (n : ℕ) :
      let Sn := shellComplex N v₀ n
      ∃ gA : C(Realization Sn, X),
        (∀ w : Realization Sn, (subcomplexIncl (N.induced_sub _) w) ∈ subcomplexSet N K₀ →
          ∀ hw : (subcomplexIncl (N.induced_sub _) w) ∈ subcomplexSet N K₀,
            gA w = g₀ ⟨subcomplexIncl (N.induced_sub _) w, hw⟩) ∧
        (∀ w : Realization Sn, ∃ a,
          H (subcomplexIncl (N.induced_sub _) w) ∈ 𝒱 (sDepth v₀ n) a ∧
            p (gA w) ∈ 𝒱 (sDepth v₀ n) a) := by
    let Sn := shellComplex N v₀ n
    let SnK₀ := Sn.inter K₀
    let incSn := subcomplexIncl (N.induced_sub (shellVertices N v₀ n))
    let HSn : C(Realization Sn, Y) := H.comp incSn
    have hSnK₀_mem : ∀ w : subcomplexSet Sn SnK₀, incSn w.1 ∈ subcomplexSet N K₀ := fun w ↦ by
      have hEq : (incSn w.1).supportSimplex = w.1.supportSimplex := by
        ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
      change (incSn w.1).supportSimplex ∈ K₀.simplices
      rw [hEq]; exact w.2.2
    let g₀Sn : C(subcomplexSet Sn SnK₀, X) :=
      ⟨fun w ↦ g₀ ⟨incSn w.1, hSnK₀_mem w⟩,
        g₀.continuous.comp (Continuous.subtype_mk (incSn.continuous.comp continuous_subtype_val) _)⟩
    obtain ⟨gA, hgA_ext, hgA_close⟩ := exists_finiteComplex_relativeLift hR
      (shellComplex_isFinite hLF v₀ n)
      (fun (_ : Finset A) (hs : _ ∈ SnK₀.simplices) ↦ hs.1) (hsDim_le v₀ n)
      (𝒱 := fun k ↦ 𝒱 (sDepth v₀ n + k)) (fun k ↦ hcov _) (fun k ↦ by
        simpa [Nat.add_assoc] using hstep (sDepth v₀ n + k))
      HSn g₀Sn (fun w ↦ ⟨HSn w.1, (hcov _ _).2, by
        change p (g₀ ⟨incSn w.1, hSnK₀_mem w⟩) ∈ _
        rw [hg₀_eq]; exact (hcov _ _).2⟩)
    refine ⟨gA, fun w _ hw ↦ ?_, fun w ↦ by
      obtain ⟨c, hc1, hc2⟩ := hgA_close w
      exact ⟨c, hc1, hc2⟩⟩
    have hw_in : w ∈ subcomplexSet Sn SnK₀ := by
      refine ⟨w.supportSimplex_mem, ?_⟩
      have hEq : (incSn w).supportSimplex = w.supportSimplex := by
        ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
      exact hEq ▸ hw
    exact hgA_ext ⟨w, hw_in⟩
  let gA (v₀ : A) (n : ℕ) : C(Realization (shellComplex N v₀ n), X) :=
    Classical.choose (hStageA v₀ n)
  have hgA_spec (v₀ : A) (n : ℕ) := Classical.choose_spec (hStageA v₀ n)
  -- Stage B: fill every finite bridge `bridgeComplex N v₀ n` rel `shell n ∪ shell (n+1) ∪ (B_n ∩ K₀)`.
  have hStageB (v₀ : A) (n : ℕ) :
      let Bn := bridgeComplex N v₀ n
      let incBn := subcomplexIncl (N.induced_sub (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1)))
      ∃ gB : C(Realization Bn, X),
        (∀ (w : Realization (shellComplex N v₀ n)) (wB : Realization Bn),
          (∀ a, wB.1 a = w.1 a) → gB wB = gA v₀ n w) ∧
        (∀ (w : Realization (shellComplex N v₀ (n + 1))) (wB : Realization Bn),
          (∀ a, wB.1 a = w.1 a) → gB wB = gA v₀ (n + 1) w) ∧
        (∀ (wB : Realization Bn) (hw : incBn wB ∈ subcomplexSet N K₀),
          gB wB = g₀ ⟨incBn wB, hw⟩) ∧
        (∀ wB : Realization Bn, ∃ c, H (incBn wB) ∈ 𝒰 c ∧ p (gB wB) ∈ 𝒰 c) := by
    let Sn := shellComplex N v₀ n
    let Sn1 := shellComplex N v₀ (n + 1)
    let Bn := bridgeComplex N v₀ n
    let B₀ := (Sn.union Sn1).union (Bn.inter K₀)
    have hSn_sub : Sn.simplices ⊆ Bn.simplices := fun s hs ↦ ⟨hs.1, fun a ha ↦ Or.inl (hs.2 a ha)⟩
    have hSn1_sub : Sn1.simplices ⊆ Bn.simplices := fun s hs ↦ ⟨hs.1, fun a ha ↦ Or.inr (hs.2 a ha)⟩
    have hB₀_sub : B₀.simplices ⊆ Bn.simplices := fun s hs ↦
      hs.elim (fun h ↦ h.elim (fun h1 ↦ hSn_sub h1) (fun h2 ↦ hSn1_sub h2)) (fun h ↦ h.1)
    let incBn := subcomplexIncl (N.induced_sub (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1)))
    have hdisj : Disjoint (subcomplexSet Bn Sn) (subcomplexSet Bn Sn1) := by
      refine Set.disjoint_left.2 fun w hw1 hw2 ↦ ?_
      obtain ⟨a, ha⟩ := w.supportSimplex_nonempty
      exact Set.disjoint_left.1 (shellVertices_disjoint (Nat.succ_ne_self n).symm) (hw1.2 a ha) (hw2.2 a ha)
    let toSn (w : subcomplexSet Bn Sn) : Realization Sn :=
      ⟨w.1.1, w.1.2.1, w.1.supportSimplex, w.2,
        fun a ha ↦ w.1.eq_zero_of_notMem_supportSimplex ha, w.1.sum_supportSimplex_eq_one⟩
    let toSn1 (w : subcomplexSet Bn Sn1) : Realization Sn1 :=
      ⟨w.1.1, w.1.2.1, w.1.supportSimplex, w.2,
        fun a ha ↦ w.1.eq_zero_of_notMem_supportSimplex ha, w.1.sum_supportSimplex_eq_one⟩
    let gB0_fun (w : subcomplexSet Bn B₀) : X :=
      if h1 : w.1 ∈ subcomplexSet Bn Sn then gA v₀ n (toSn ⟨w.1, h1⟩)
      else if h2 : w.1 ∈ subcomplexSet Bn Sn1 then gA v₀ (n + 1) (toSn1 ⟨w.1, h2⟩)
      else g₀ ⟨incBn w.1, by
        have hEq : (incBn w.1).supportSimplex = w.1.supportSimplex := by
          ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
        change (incBn w.1).supportSimplex ∈ K₀.simplices
        rw [hEq]
        rcases w.2 with (h | h) | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h.2⟩
    have hgB0_on_Sn : ∀ (w : subcomplexSet Bn B₀) (h1 : w.1 ∈ subcomplexSet Bn Sn),
        gB0_fun w = gA v₀ n (toSn ⟨w.1, h1⟩) := fun w h1 ↦ by
      dsimp only [gB0_fun]; split_ifs; rfl
    have hgB0_on_Sn1 : ∀ (w : subcomplexSet Bn B₀) (h2 : w.1 ∈ subcomplexSet Bn Sn1),
        gB0_fun w = gA v₀ (n + 1) (toSn1 ⟨w.1, h2⟩) := fun w h2 ↦ by
      dsimp only [gB0_fun]
      have hnot1 : w.1 ∉ subcomplexSet Bn Sn := Set.disjoint_right.1 hdisj h2
      split_ifs; rfl
    have hgB0_on_K₀ : ∀ (w : subcomplexSet Bn B₀) (hK : incBn w.1 ∈ subcomplexSet N K₀),
        gB0_fun w = g₀ ⟨incBn w.1, hK⟩ := fun w hK ↦ by
      dsimp only [gB0_fun]
      split_ifs with h1 h2
      · have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ n)) (toSn ⟨w.1, h1⟩) = incBn w.1 :=
          Realization.ext fun _ ↦ rfl
        have hK' : subcomplexIncl (N.induced_sub (shellVertices N v₀ n)) (toSn ⟨w.1, h1⟩) ∈
            subcomplexSet N K₀ := hinc.symm ▸ hK
        rw [(hgA_spec v₀ n).1 (toSn ⟨w.1, h1⟩) hK' hK']
        exact congrArg g₀ (Subtype.ext hinc)
      · have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ (n + 1))) (toSn1 ⟨w.1, h2⟩) =
            incBn w.1 := Realization.ext fun _ ↦ rfl
        have hK' : subcomplexIncl (N.induced_sub (shellVertices N v₀ (n + 1))) (toSn1 ⟨w.1, h2⟩) ∈
            subcomplexSet N K₀ := hinc.symm ▸ hK
        rw [(hgA_spec v₀ (n + 1)).1 (toSn1 ⟨w.1, h2⟩) hK' hK']
        exact congrArg g₀ (Subtype.ext hinc)
      · rfl
    have hBnLF : Bn.IsLocallyFinite := (bridgeComplex_isFinite hLF v₀ n).isLocallyFinite
    have hgB0_cont : Continuous gB0_fun := by
      let C1 : Set (subcomplexSet Bn B₀) := Subtype.val ⁻¹' subcomplexSet Bn Sn
      let C2 : Set (subcomplexSet Bn B₀) := Subtype.val ⁻¹' subcomplexSet Bn Sn1
      let C3 : Set (subcomplexSet Bn B₀) := Subtype.val ⁻¹' subcomplexSet Bn (Bn.inter K₀)
      have hC1 : IsClosed C1 := (isClosed_subcomplexSet_of_isLocallyFinite hBnLF).preimage continuous_subtype_val
      have hC2 : IsClosed C2 := (isClosed_subcomplexSet_of_isLocallyFinite hBnLF).preimage continuous_subtype_val
      have hC3 : IsClosed C3 := (isClosed_subcomplexSet_of_isLocallyFinite hBnLF).preimage continuous_subtype_val
      have hcovC : C1 ∪ C2 ∪ C3 = Set.univ := by
        ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
        rcases w.2 with (h | h) | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      have hc1 : ContinuousOn gB0_fun C1 := by
        rw [continuousOn_iff_continuous_domRestrict]
        let f1 : C(C1, Realization Sn) :=
          ⟨fun q ↦ toSn ⟨q.1.1, q.2⟩,
            Continuous.subtype_mk (continuous_pi fun a ↦
              (Realization.continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩
        have heq : C1.domRestrict gB0_fun = (gA v₀ n).comp f1 := by
          funext q; exact hgB0_on_Sn q.1 q.2
        rw [heq]; exact ((gA v₀ n).comp f1).continuous
      have hc2 : ContinuousOn gB0_fun C2 := by
        rw [continuousOn_iff_continuous_domRestrict]
        let f2 : C(C2, Realization Sn1) :=
          ⟨fun q ↦ toSn1 ⟨q.1.1, q.2⟩,
            Continuous.subtype_mk (continuous_pi fun a ↦
              (Realization.continuous_apply a).comp (continuous_subtype_val.comp continuous_subtype_val)) _⟩
        have heq : C2.domRestrict gB0_fun = (gA v₀ (n + 1)).comp f2 := by
          funext q; exact hgB0_on_Sn1 q.1 q.2
        rw [heq]; exact ((gA v₀ (n + 1)).comp f2).continuous
      have hc3 : ContinuousOn gB0_fun C3 := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hmem3 : ∀ q : C3, incBn q.1.1 ∈ subcomplexSet N K₀ := fun q ↦ by
          have hEq : (incBn q.1.1).supportSimplex = q.1.1.supportSimplex := by
            ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
          change (incBn q.1.1).supportSimplex ∈ K₀.simplices
          rw [hEq]; exact q.2.2
        let f3 : C(C3, subcomplexSet N K₀) :=
          ⟨fun q ↦ ⟨incBn q.1.1, hmem3 q⟩,
            Continuous.subtype_mk (incBn.continuous.comp
              (continuous_subtype_val.comp continuous_subtype_val)) _⟩
        have heq : C3.domRestrict gB0_fun = g₀.comp f3 := by
          funext q; exact hgB0_on_K₀ q.1 (hmem3 q)
        rw [heq]; exact (g₀.comp f3).continuous
      rw [← continuousOn_univ, ← hcovC]
      exact (hc1.union_of_isClosed hc2 hC1 hC2).union_of_isClosed hc3 (hC1.union hC2) hC3
    let gB0 : C(subcomplexSet Bn B₀, X) := ⟨gB0_fun, hgB0_cont⟩
    have hB₀close : ∀ w : subcomplexSet Bn B₀,
        ∃ a, H (incBn w.1) ∈ 𝒱 (bDim v₀ n + 2) a ∧ p (gB0 w) ∈ 𝒱 (bDim v₀ n + 2) a := by
      intro w
      rcases w.2 with (h1 | h2) | h3
      · rw [show gB0 w = gA v₀ n (toSn ⟨w.1, h1⟩) from hgB0_on_Sn w h1]
        obtain ⟨a, haH, hap⟩ := (hgA_spec v₀ n).2 (toSn ⟨w.1, h1⟩)
        obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (hbDim_le_sDepth_left v₀ n) a
        have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ n)) (toSn ⟨w.1, h1⟩) = incBn w.1 :=
          Realization.ext fun _ ↦ rfl
        rw [hinc] at haH
        exact ⟨c, hc haH, hc hap⟩
      · rw [show gB0 w = gA v₀ (n + 1) (toSn1 ⟨w.1, h2⟩) from hgB0_on_Sn1 w h2]
        obtain ⟨a, haH, hap⟩ := (hgA_spec v₀ (n + 1)).2 (toSn1 ⟨w.1, h2⟩)
        obtain ⟨c, hc⟩ := chain_refines_of_le hcov hstep (hbDim_le_sDepth_right v₀ n) a
        have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ (n + 1))) (toSn1 ⟨w.1, h2⟩) =
            incBn w.1 := Realization.ext fun _ ↦ rfl
        rw [hinc] at haH
        exact ⟨c, hc haH, hc hap⟩
      · have hK : incBn w.1 ∈ subcomplexSet N K₀ := by
          have hEq : (incBn w.1).supportSimplex = w.1.supportSimplex := by
            ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
          change (incBn w.1).supportSimplex ∈ K₀.simplices; rw [hEq]; exact h3.2
        rw [show gB0 w = g₀ ⟨incBn w.1, hK⟩ from hgB0_on_K₀ w hK, hg₀_eq]
        exact ⟨H (incBn w.1), (hcov _ _).2, (hcov _ _).2⟩
    obtain ⟨gB, hgB_ext, hgB_close⟩ := exists_finiteComplex_relativeLift hR
      (bridgeComplex_isFinite hLF v₀ n) hB₀_sub (hbDim_le v₀ n) hcov hstep
      (H.comp incBn) gB0 hB₀close
    refine ⟨gB, fun w wB heq ↦ ?_, fun w wB heq ↦ ?_, fun wB hw ↦ ?_, fun wB ↦ ?_⟩
    · have h1 : wB ∈ subcomplexSet Bn Sn := by
        have hEq : wB.supportSimplex = w.supportSimplex := by
          ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff, heq a]
        change wB.supportSimplex ∈ Sn.simplices; rw [hEq]; exact w.supportSimplex_mem
      rw [hgB_ext ⟨wB, Or.inl (Or.inl h1)⟩, show gB0 ⟨wB, Or.inl (Or.inl h1)⟩ = gA v₀ n (toSn ⟨wB, h1⟩) from
        hgB0_on_Sn _ h1]
      exact congrArg (gA v₀ n) (Realization.ext heq)
    · have h2 : wB ∈ subcomplexSet Bn Sn1 := by
        have hEq : wB.supportSimplex = w.supportSimplex := by
          ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff, heq a]
        change wB.supportSimplex ∈ Sn1.simplices; rw [hEq]; exact w.supportSimplex_mem
      rw [hgB_ext ⟨wB, Or.inl (Or.inr h2)⟩, show gB0 ⟨wB, Or.inl (Or.inr h2)⟩ = gA v₀ (n + 1) (toSn1 ⟨wB, h2⟩) from
        hgB0_on_Sn1 _ h2]
      exact congrArg (gA v₀ (n + 1)) (Realization.ext heq)
    · have h3 : wB ∈ subcomplexSet Bn (Bn.inter K₀) := by
        refine ⟨wB.supportSimplex_mem, ?_⟩
        have hEq : (incBn wB).supportSimplex = wB.supportSimplex := by
          ext a; rw [mem_supportSimplex_iff, mem_supportSimplex_iff]; rfl
        exact hEq ▸ hw
      rw [hgB_ext ⟨wB, Or.inr h3⟩, show gB0 ⟨wB, Or.inr h3⟩ = g₀ ⟨incBn wB, hw⟩ from hgB0_on_K₀ _ hw]
    · rw [← h𝒱0]; exact hgB_close wB
  let gB (v₀ : A) (n : ℕ) : C(Realization (bridgeComplex N v₀ n), X) :=
    Classical.choose (hStageB v₀ n)
  have hgB_spec (v₀ : A) (n : ℕ) := Classical.choose_spec (hStageB v₀ n)
  -- Helper: any simplex `s ∈ N.simplices` has a canonical `(v₀, n)` placing it in `bridgeComplex N v₀ n`.
  have hrep_of (w : Realization N) :
      let a₀ := Classical.choose w.supportSimplex_nonempty
      let v₀ := componentRep N a₀
      let n := w.supportSimplex.inf' w.supportSimplex_nonempty (graphDist N v₀)
      w.supportSimplex ∈ (bridgeComplex N v₀ n).simplices := by
    intro a₀ v₀ n
    have ha₀ : a₀ ∈ w.supportSimplex := Classical.choose_spec w.supportSimplex_nonempty
    obtain ⟨a_min, ha_min_s, ha_min_eq⟩ :=
      Finset.exists_mem_eq_inf' w.supportSimplex_nonempty (graphDist N v₀)
    have hcomp_a₀ : SameComponent N v₀ a₀ := sameComponent_componentRep N a₀
    have hcomp_min : SameComponent N v₀ a_min :=
      sameComponent_trans hcomp_a₀ (sameComponent_of_mem_simplex w.supportSimplex_mem ha₀ ha_min_s)
    refine ⟨w.supportSimplex_mem, fun b hb ↦ ?_⟩
    have hcomp_b : SameComponent N v₀ b :=
      sameComponent_trans hcomp_min (sameComponent_of_mem_simplex w.supportSimplex_mem ha_min_s hb)
    have hge : n ≤ graphDist N v₀ b := Finset.inf'_le (graphDist N v₀) hb
    have hle : graphDist N v₀ b ≤ n + 1 := by
      change graphDist N v₀ b ≤ w.supportSimplex.inf' w.supportSimplex_nonempty (graphDist N v₀) + 1
      rw [ha_min_eq]
      exact graphDist_le_succ_of_adj hcomp_min ⟨w.supportSimplex, w.supportSimplex_mem, ha_min_s, hb⟩
    rcases Nat.le_succ_iff.1 hle with hle' | heq
    · exact Or.inl ⟨hcomp_b, le_antisymm hle' hge⟩
    · exact Or.inr ⟨hcomp_b, heq⟩
  let g_fun (w : Realization N) : X :=
    let a₀ := Classical.choose w.supportSimplex_nonempty
    let v₀ := componentRep N a₀
    let n := w.supportSimplex.inf' w.supportSimplex_nonempty (graphDist N v₀)
    let wB : Realization (bridgeComplex N v₀ n) :=
      ⟨w.1, w.2.1, w.supportSimplex, hrep_of w,
        fun a ha ↦ w.eq_zero_of_notMem_supportSimplex ha, w.sum_supportSimplex_eq_one⟩
    gB v₀ n wB
  -- Key agreement: for ANY `s ∈ N.simplices`, `g_fun` agrees with `gB v₀ n_s` on all of `closedSimplex N s`!
  have hg_agree : ∀ (s : Finset A) (hs : s ∈ N.simplices) (v₀ : A) (n : ℕ)
      (hsB : s ∈ (bridgeComplex N v₀ n).simplices)
      (hv₀ : ∀ a ∈ s, componentRep N a = v₀)
      (w : Realization N) (hw : w ∈ closedSimplex N s),
      g_fun w = gB v₀ n ⟨w.1, w.2.1, s, hsB, hw,
        w.sum_eq_one_of_supportSimplex_subset (mem_closedSimplex_iff_supportSimplex_subset.1 hw)⟩ := by
    intro s hs v₀ n hsB hv₀ w hw
    have hsub_s : w.supportSimplex ⊆ s := mem_closedSimplex_iff_supportSimplex_subset.1 hw
    let a₀ := Classical.choose w.supportSimplex_nonempty
    have ha₀s : a₀ ∈ s := hsub_s (Classical.choose_spec w.supportSimplex_nonempty)
    have hv₀_eq : componentRep N a₀ = v₀ := hv₀ a₀ ha₀s
    let nw := w.supportSimplex.inf' w.supportSimplex_nonempty (graphDist N (componentRep N a₀))
    let wB_self : Realization (bridgeComplex N (componentRep N a₀) nw) :=
      ⟨w.1, w.2.1, w.supportSimplex, hrep_of w,
        fun a ha ↦ w.eq_zero_of_notMem_supportSimplex ha, w.sum_supportSimplex_eq_one⟩
    let wB_target : Realization (bridgeComplex N v₀ n) :=
      ⟨w.1, w.2.1, s, hsB, hw, w.sum_eq_one_of_supportSimplex_subset hsub_s⟩
    change gB (componentRep N a₀) nw wB_self = gB v₀ n wB_target
    -- Rewrite `componentRep N a₀` to `v₀`.
    have hnw_bounds : ∀ b ∈ w.supportSimplex, graphDist N v₀ b = n ∨ graphDist N v₀ b = n + 1 :=
      fun b hb ↦ (hsB.2 b (hsub_s hb)).imp (fun h ↦ h.2) (fun h ↦ h.2)
    have hnw_eq : nw = n ∨ nw = n + 1 := by
      obtain ⟨b_min, hb_min_s, hb_min_eq⟩ :=
        Finset.exists_mem_eq_inf' w.supportSimplex_nonempty (graphDist N (componentRep N a₀))
      have hnw_val : nw = graphDist N v₀ b_min := by
        dsimp only [nw]; rw [hb_min_eq, hv₀_eq]
      rw [hnw_val]
      exact hnw_bounds b_min hb_min_s
    have htrans : ∀ (v₁ : A) (hv : v₁ = v₀) (k : ℕ) (w1 : Realization (bridgeComplex N v₁ k)),
        (∀ a, w1.1 a = w.1 a) → k = n ∨ k = n + 1 →
        gB v₁ k w1 = gB v₀ n wB_target := by
      intro v₁ hv k w1 hw1 hk
      subst hv
      rcases hk with rfl | rfl
      · exact congrArg (gB v₁ k) (Realization.ext hw1)
      · -- Here `k = n + 1`, so every `b ∈ w.supportSimplex` has `graphDist N v₁ b = n + 1`!
        have hall_n1 : ∀ b ∈ w.supportSimplex, b ∈ shellVertices N v₁ (n + 1) := by
          intro b hb
          have hge : n + 1 ≤ graphDist N v₁ b := by
            have hmem1 : b ∈ w1.supportSimplex := by
              rw [mem_supportSimplex_iff, hw1 b]; exact (w.mem_supportSimplex_iff b).1 hb
            rcases w1.supportSimplex_mem.2 b hmem1 with h | h
            · exact h.2.ge
            · have h2 := h.2; omega
          rcases hsB.2 b (hsub_s hb) with h | h
          · have h2 := h.2; omega
          · exact h
        let wS : Realization (shellComplex N v₁ (n + 1)) :=
          ⟨w.1, w.2.1, w.supportSimplex, ⟨w.supportSimplex_mem, hall_n1⟩,
            fun a ha ↦ w.eq_zero_of_notMem_supportSimplex ha, w.sum_supportSimplex_eq_one⟩
        have h1 := (hgB_spec v₁ (n + 1)).1 wS w1 hw1
        have h2 := (hgB_spec v₁ n).2.1 wS wB_target (fun _ ↦ rfl)
        exact h1.trans h2.symm
    exact htrans (componentRep N a₀) hv₀_eq nw wB_self (fun _ ↦ rfl) hnw_eq
  have hg_cont : Continuous g_fun := by
    refine continuous_of_continuousOn_closedSimplex hLF g_fun fun s hs ↦ ?_
    obtain ⟨a_s, ha_s⟩ := N.nonempty_of_mem hs
    let v₀ := componentRep N a_s
    have hv₀ : ∀ a ∈ s, componentRep N a = v₀ := fun a ha ↦
      componentRep_eq_of_sameComponent (sameComponent_of_mem_simplex hs ha ha_s)
    obtain ⟨n, hsB⟩ := mem_bridgeComplex_of_sameComponent hs ha_s (sameComponent_componentRep N a_s)
    rw [continuousOn_iff_continuous_domRestrict]
    let toBn : C(closedSimplex N s, Realization (bridgeComplex N v₀ n)) :=
      ⟨fun q ↦ ⟨q.1.1, q.1.2.1, s, hsB, q.2,
          q.1.sum_eq_one_of_supportSimplex_subset (mem_closedSimplex_iff_supportSimplex_subset.1 q.2)⟩,
        Continuous.subtype_mk (continuous_pi fun a ↦ (Realization.continuous_apply a).comp continuous_subtype_val) _⟩
    have heq : (closedSimplex N s).domRestrict g_fun = (gB v₀ n).comp toBn := by
      funext q
      exact hg_agree s hs v₀ n hsB hv₀ q.1 q.2
    rw [heq]
    exact ((gB v₀ n).comp toBn).continuous
  refine ⟨⟨g_fun, hg_cont⟩, fun w ↦ ?_, fun w ↦ ?_⟩
  · let a₀ := Classical.choose w.1.supportSimplex_nonempty
    let v₀ := componentRep N a₀
    let n := w.1.supportSimplex.inf' w.1.supportSimplex_nonempty (graphDist N v₀)
    let wB : Realization (bridgeComplex N v₀ n) :=
      ⟨w.1.1, w.1.2.1, w.1.supportSimplex, hrep_of w.1,
        fun a ha ↦ w.1.eq_zero_of_notMem_supportSimplex ha, w.1.sum_supportSimplex_eq_one⟩
    have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1))) wB = w.1 :=
      Realization.ext fun _ ↦ rfl
    have hw' : subcomplexIncl (N.induced_sub (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1))) wB ∈
        subcomplexSet N K₀ := hinc.symm ▸ w.2
    change gB v₀ n wB = g₀ w
    rw [(hgB_spec v₀ n).2.2.1 wB hw']
    exact congrArg g₀ (Subtype.ext hinc)
  · let a₀ := Classical.choose w.supportSimplex_nonempty
    let v₀ := componentRep N a₀
    let n := w.supportSimplex.inf' w.supportSimplex_nonempty (graphDist N v₀)
    let wB : Realization (bridgeComplex N v₀ n) :=
      ⟨w.1, w.2.1, w.supportSimplex, hrep_of w,
        fun a ha ↦ w.eq_zero_of_notMem_supportSimplex ha, w.sum_supportSimplex_eq_one⟩
    have hinc : subcomplexIncl (N.induced_sub (shellVertices N v₀ n ∪ shellVertices N v₀ (n + 1))) wB = w :=
      Realization.ext fun _ ↦ rfl
    obtain ⟨c, hHc, hpc⟩ := (hgB_spec v₀ n).2.2.2 wB
    rw [hinc] at hHc
    exact ⟨c, hHc, hpc⟩

/-! ### Section 5: Haver's criterion and HTT Proposition 7.3.6.6 (2) ⇒ (1) -/

/-- **Global fine homotopy equivalence from open-restriction homotopy equivalences** for maps
between locally compact normed neighborhood retracts. -/
private theorem isFineHomotopyEquivalence_of_isNormedNeighborhoodRetract
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    (hX : IsNormedNeighborhoodRetract X) (hY : IsNormedNeighborhoodRetract Y)
    {p : C(X, Y)} (hR : RestrictsToHomotopyEquivalences p) :
    IsFineHomotopyEquivalence p := by
  intro 𝒰 h𝒰
  have hMetY : MetrizableSpace Y := hY.metrizableSpace
  -- Build a short hierarchy of open covers `𝒰₄ < 𝒰₃ < 𝒰₂ < 𝒰₁ < 𝒰` on `Y`.
  obtain ⟨𝒰₁, h𝒰₁, hstar₁⟩ := exists_setStarRefinement_of_metrizable h𝒰
  obtain ⟨𝒰₂, h𝒰₂, hstar₂⟩ := exists_setStarRefinement_of_metrizable h𝒰₁
  obtain ⟨𝒰₃, h𝒰₃, hclose₃⟩ := exists_closeMaps_homotopy hY h𝒰₂
  obtain ⟨𝒰₄, h𝒰₄, hstar₄⟩ := exists_setStarRefinement_of_metrizable h𝒰₃
  -- Step 1: Dominate `Y` by a locally finite complex `N`, lift `ψ_Y` to `g_N`, set `g := g_N ∘ φ_Y`.
  obtain ⟨N, hNLF, φY, ψY, HY, hHY0, hHY1, hHYtrack⟩ :=
    exists_locallyFiniteComplex_domination hY h𝒰₄
  let emptyN := SimplicialComplex.empty Y
  let g₀_empty : C(subcomplexSet N emptyN, X) :=
    ⟨fun w ↦ False.elim w.2, continuous_iff_continuousAt.2 fun w ↦ False.elim w.2⟩
  obtain ⟨gN, _, hgN_close⟩ := exists_locallyFiniteComplex_relativeLift hY hR hNLF
    (fun _ h ↦ False.elim h) ψY g₀_empty (fun w ↦ False.elim w.2) h𝒰₄
  let g : C(Y, X) := gN.comp φY
  have hpg_close : ∀ y : Y, ∃ a, y ∈ 𝒰₃ a ∧ p (g y) ∈ 𝒰₃ a := by
    intro y
    obtain ⟨a₁, ha₁⟩ := hHYtrack y
    have hy_in : y ∈ 𝒰₄ a₁ := hHY0 y ▸ ha₁ 0
    have hψ_in : ψY (φY y) ∈ 𝒰₄ a₁ := hHY1 y ▸ ha₁ 1
    obtain ⟨a₂, hψ_in2, hpg_in2⟩ := hgN_close (φY y)
    obtain ⟨c, hc⟩ := hstar₄ a₁
    exact ⟨c, hc a₁ ⟨y, hy_in, hy_in⟩ hy_in, hc a₂ ⟨ψY (φY y), hψ_in2, hψ_in⟩ hpg_in2⟩
  -- `hY : C(Y × I, Y)` from `id_Y` to `p ∘ g` with `𝒰₂`-tracks (hence `𝒰`-tracks!).
  obtain ⟨hY_hom, hhY0, hhY1, hhYtrack⟩ := hclose₃ (ContinuousMap.id Y) (p.comp g) hpg_close
  have hhY_𝒰 : ∀ y : Y, ∃ c, ∀ t : I, hY_hom (y, t) ∈ 𝒰 c := by
    intro y
    obtain ⟨a, ha⟩ := hhYtrack y
    obtain ⟨b, hb⟩ := hstar₂ a
    obtain ⟨c, hc⟩ := hstar₁ b
    have ha_ne : (𝒰₂ a ∩ 𝒰₂ a).Nonempty := ⟨a, (h𝒰₂ a).2, (h𝒰₂ a).2⟩
    have hb_ne : (𝒰₁ b ∩ 𝒰₁ b).Nonempty := ⟨b, (h𝒰₁ b).2, (h𝒰₁ b).2⟩
    exact ⟨c, fun t ↦ hc b hb_ne (hb a ha_ne (ha t))⟩
  -- Step 2: Dominate `X` by a locally finite complex `L` subordinate to `p ⁻¹' 𝒰₂`.
  let 𝒱X : X → Set X := fun x ↦ p ⁻¹' 𝒰₂ (p x)
  have h𝒱X : IsOpenCover 𝒱X := fun x ↦ ⟨(h𝒰₂ (p x)).1.preimage p.continuous, (h𝒰₂ (p x)).2⟩
  obtain ⟨L, hLLF, φX, ψX, HX_dom, hHX_dom0, hHX_dom1, hHX_dom_track⟩ :=
    exists_locallyFiniteComplex_domination hX h𝒱X
  -- Step 3: Build the prism triangulation `prismComplex L` and lift `H_prism (w, t) := hY_hom (p (ψX w), t)`.
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let P := prismComplex L
  let P₀ := prismBoundary L
  have hPLF : P.IsLocallyFinite := prismComplex_isLocallyFinite hLLF
  let pToP := prismToProd L hLLF
  let pFromP := prodToPrism L hLLF
  let H_prism : C(Realization P, Y) :=
    ⟨fun w ↦ hY_hom (p (ψX (pToP w).1), (pToP w).2),
      hY_hom.continuous.comp ((p.continuous.comp (ψX.continuous.comp
        (continuous_fst.comp pToP.continuous))).prodMk (continuous_snd.comp pToP.continuous))⟩
  -- Boundary map `g₀_prism : subcomplexSet P P₀ → X`: `ψX` on `L × {0}` and `g ∘ p ∘ ψX` on `L × {1}`.
  let P₀_bot : SimplicialComplex (X × Bool) :=
    { simplices := { s ∈ P.simplices | ∀ q ∈ s, q.2 = false }
      nonempty_of_mem := fun hs ↦ P.nonempty_of_mem hs.1
      down_closed := fun hs hts ht ↦ ⟨P.down_closed hs.1 hts ht, fun q hq ↦ hs.2 q (hts hq)⟩ }
  let P₀_top : SimplicialComplex (X × Bool) :=
    { simplices := { s ∈ P.simplices | ∀ q ∈ s, q.2 = true }
      nonempty_of_mem := fun hs ↦ P.nonempty_of_mem hs.1
      down_closed := fun hs hts ht ↦ ⟨P.down_closed hs.1 hts ht, fun q hq ↦ hs.2 q (hts hq)⟩ }
  have hbot_t0 : ∀ w : Realization P, w ∈ subcomplexSet P P₀_bot → (pToP w).2 = 0 := by
    intro w hw; apply Subtype.ext
    rw [prismToProd_snd, Set.Icc.coe_zero]
    refine Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨hqs, hqt⟩ := Finset.mem_filter.1 hq
    have hf := hw.2 q hqs
    rw [hf] at hqt; exact absurd hqt Bool.false_ne_true
  have htop_t1 : ∀ w : Realization P, w ∈ subcomplexSet P P₀_top → (pToP w).2 = 1 := by
    intro w hw; apply Subtype.ext
    rw [prismToProd_snd, Set.Icc.coe_one]
    have hfilt : w.supportSimplex.filter (fun q ↦ q.2 = true) = w.supportSimplex :=
      Finset.filter_true_of_mem fun q hq ↦ hw.2 q hq
    rw [hfilt]; exact w.sum_supportSimplex_eq_one
  let g₀_prism_fun (w : subcomplexSet P P₀) : X :=
    if w.1 ∈ subcomplexSet P P₀_bot then ψX (pToP w.1).1 else g (p (ψX (pToP w.1).1))
  have hg₀_prism_cont : Continuous g₀_prism_fun := by
    let C1 : Set (subcomplexSet P P₀) := Subtype.val ⁻¹' subcomplexSet P P₀_bot
    let C2 : Set (subcomplexSet P P₀) := Subtype.val ⁻¹' subcomplexSet P P₀_top
    have hC1 : IsClosed C1 := (isClosed_subcomplexSet_of_isLocallyFinite hPLF).preimage continuous_subtype_val
    have hC2 : IsClosed C2 := (isClosed_subcomplexSet_of_isLocallyFinite hPLF).preimage continuous_subtype_val
    have hcovC : C1 ∪ C2 = Set.univ := by
      ext w; simp only [Set.mem_union, Set.mem_univ, iff_true]
      rcases w.2.2 with h | h
      · exact Or.inl ⟨w.1.supportSimplex_mem, h⟩
      · exact Or.inr ⟨w.1.supportSimplex_mem, h⟩
    have hc1 : ContinuousOn g₀_prism_fun C1 :=
      (ψX.continuous.comp (continuous_fst.comp (pToP.continuous.comp continuous_subtype_val))).continuousOn.congr
        fun w hw ↦ by
          dsimp only [g₀_prism_fun]; split_ifs with h
          · rfl
          · exact absurd hw h
    have hc2 : ContinuousOn g₀_prism_fun C2 :=
      (g.continuous.comp (p.continuous.comp (ψX.continuous.comp
        (continuous_fst.comp (pToP.continuous.comp continuous_subtype_val))))).continuousOn.congr
        fun w hw ↦ by
          dsimp only [g₀_prism_fun]
          have hnot : w.1 ∉ subcomplexSet P P₀_bot := by
            intro hbot
            obtain ⟨q, hq⟩ := w.1.supportSimplex_nonempty
            have h1 := hbot.2 q hq
            have h2 := hw.2 q hq
            rw [h1] at h2; exact Bool.false_ne_true h2
          split_ifs with h
          · exact absurd h hnot
          · rfl
    rw [← continuousOn_univ, ← hcovC]
    exact hc1.union_of_isClosed hc2 hC1 hC2
  let g₀_prism : C(subcomplexSet P P₀, X) := ⟨g₀_prism_fun, hg₀_prism_cont⟩
  have hg₀_prism_eq : ∀ w : subcomplexSet P P₀, p (g₀_prism w) = H_prism w.1 := by
    intro w
    dsimp only [g₀_prism, ContinuousMap.coe_mk, g₀_prism_fun, H_prism]
    split_ifs with hbot
    · rw [hbot_t0 w.1 hbot, hhY0]; rfl
    · have htop : w.1 ∈ subcomplexSet P P₀_top := by
        rcases w.2.2 with h | h
        · exact absurd ⟨w.1.supportSimplex_mem, h⟩ hbot
        · exact ⟨w.1.supportSimplex_mem, h⟩
      rw [htop_t1 w.1 htop, hhY1]; rfl
  obtain ⟨K_prism, hK_ext, hK_close⟩ := exists_locallyFiniteComplex_relativeLift hY hR hPLF
    (prismBoundary_sub L) H_prism g₀_prism hg₀_prism_eq h𝒰₂
  let K_hom : C(Realization L × I, X) := K_prism.comp pFromP
  have hK0 : ∀ u : Realization L, K_hom (u, 0) = ψX u := fun u ↦ by
    have hmem : pFromP (u, 0) ∈ subcomplexSet P P₀ := prodToPrism_zero_mem_boundary hLLF u
    have hbot : pFromP (u, 0) ∈ subcomplexSet P P₀_bot := by
      refine ⟨(pFromP (u, 0)).supportSimplex_mem, fun q hq ↦ ?_⟩
      have hne := ((pFromP (u, 0)).mem_supportSimplex_iff q).1 hq
      rw [prodToPrism_zero_apply] at hne
      cases hq2 : q.2
      · rfl
      · simp [hq2] at hne
    change K_prism (pFromP (u, 0)) = ψX u
    rw [hK_ext ⟨pFromP (u, 0), hmem⟩]
    change g₀_prism_fun ⟨pFromP (u, 0), hmem⟩ = ψX u
    dsimp only [g₀_prism_fun]; split_ifs with h
    · rw [show (pToP (pFromP (u, 0))).1 = u from congrArg Prod.fst (prismToProd_prodToPrism hLLF (u, 0))]
    · exact absurd hbot h
  have hK1 : ∀ u : Realization L, K_hom (u, 1) = g (p (ψX u)) := fun u ↦ by
    have hmem : pFromP (u, 1) ∈ subcomplexSet P P₀ := prodToPrism_one_mem_boundary hLLF u
    have hnotbot : pFromP (u, 1) ∉ subcomplexSet P P₀_bot := by
      intro hbot
      obtain ⟨q, hq⟩ := (pFromP (u, 1)).supportSimplex_nonempty
      have hne := ((pFromP (u, 1)).mem_supportSimplex_iff q).1 hq
      rw [prodToPrism_one_apply, hbot.2 q hq] at hne
      simp at hne
    change K_prism (pFromP (u, 1)) = g (p (ψX u))
    rw [hK_ext ⟨pFromP (u, 1), hmem⟩]
    change g₀_prism_fun ⟨pFromP (u, 1), hmem⟩ = g (p (ψX u))
    dsimp only [g₀_prism_fun]; split_ifs with h
    · exact absurd h hnotbot
    · rw [show (pToP (pFromP (u, 1))).1 = u from congrArg Prod.fst (prismToProd_prodToPrism hLLF (u, 1))]
  -- Step 4: Concatenate `HX_dom` (from `id_X` to `ψX ∘ φX`), `K_hom ∘ (φX × id)`, and
  -- `g ∘ p ∘ HX_dom.symm` (from `g ∘ p ∘ ψX ∘ φX` to `g ∘ p`)!
  let Seg2 : C(X × I, X) :=
    ⟨fun q ↦ K_hom (φX q.1, q.2),
      K_hom.continuous.comp ((φX.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  let Seg3 : C(X × I, X) :=
    ⟨fun q ↦ g (p (HX_dom (q.1, unitInterval.symm q.2))),
      g.continuous.comp (p.continuous.comp (HX_dom.continuous.comp
        (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))))⟩
  have hm12 : ∀ x : X, HX_dom (x, 1) = Seg2 (x, 0) := fun x ↦ (hHX_dom1 x).trans (hK0 (φX x)).symm
  let Seg12 := concatH HX_dom Seg2 hm12
  have hm123 : ∀ x : X, Seg12 (x, 1) = Seg3 (x, 0) := fun x ↦ by
    rw [concatH_one]
    dsimp only [Seg2, Seg3, ContinuousMap.coe_mk]
    rw [unitInterval.symm_zero, hK1 (φX x), hHX_dom1 x]
  let hX_hom := concatH Seg12 Seg3 hm123
  refine ⟨g, hY_hom, hX_hom, hhY0, hhY1, fun x ↦ ?_, fun x ↦ ?_, hhY_𝒰, fun x ↦ ?_⟩
  · rw [concatH_zero, concatH_zero]; exact hHX_dom0 x
  · rw [concatH_one]
    dsimp only [Seg3, ContinuousMap.coe_mk]
    rw [unitInterval.symm_one, hHX_dom0 x]
  · -- Track bound: show `∀ t, p (hX_hom (x, t)) ∈ 𝒰 c` for a single `c` depending only on `x`!
    -- Segment 1: `p (HX_dom (x, t)) ∈ 𝒰₂ a₁` for all `t` (where `a₁` comes from `hHX_dom_track x`).
    obtain ⟨x₀, hx₀⟩ := hHX_dom_track x
    let a₁ : Y := p x₀
    have hS1 : ∀ t : I, p (HX_dom (x, t)) ∈ 𝒰₂ a₁ := fun t ↦ hx₀ t
    have hbase1 : p (ψX (φX x)) ∈ 𝒰₂ a₁ := hHX_dom1 x ▸ hS1 1
    -- Segment 2: `H_prism (pFromP (φX x, t)) = hY_hom (p (ψX (φX x)), t) ∈ 𝒰₂ a₂`, and
    -- `p (K_hom (φX x, t))` is `𝒰₂`-close to `H_prism (pFromP (φX x, t))`, hence in `𝒰₁ b₂`!
    obtain ⟨a₂, ha₂⟩ := hhYtrack (p (ψX (φX x)))
    obtain ⟨b₂, hb₂⟩ := hstar₂ a₂
    have hS2 : ∀ t : I, p (Seg2 (x, t)) ∈ 𝒰₁ b₂ := fun t ↦ by
      obtain ⟨a_t, hHt, hKt⟩ := hK_close (pFromP (φX x, t))
      have hHt_eq : H_prism (pFromP (φX x, t)) = hY_hom (p (ψX (φX x)), t) := by
        change hY_hom (p (ψX (pToP (pFromP (φX x, t))).1), (pToP (pFromP (φX x, t))).2) = _
        rw [prismToProd_prodToPrism hLLF (φX x, t)]
      rw [hHt_eq] at hHt
      exact hb₂ a_t ⟨hY_hom (p (ψX (φX x)), t), hHt, ha₂ t⟩ hKt
    have hbase2 : p (ψX (φX x)) ∈ 𝒰₁ b₂ := by
      have := hS2 0
      change p (K_hom (φX x, 0)) ∈ 𝒰₁ b₂ at this
      rwa [hK0] at this
    -- Segment 3: for every `t`, `p (HX_dom (x, symm t)) ∈ 𝒰₂ a₁`, and `p (g (p (HX_dom ...)))`
    -- is `𝒰₂`-close to `p (HX_dom (x, symm t))` (via `hhYtrack`), hence in `𝒰₁ b₁`!
    obtain ⟨b₁, hb₁⟩ := hstar₂ a₁
    have hS1_in_b₁ : ∀ t : I, p (HX_dom (x, t)) ∈ 𝒰₁ b₁ := fun t ↦
      hb₁ a₁ ⟨a₁, (h𝒰₂ a₁).2, (h𝒰₂ a₁).2⟩ (hS1 t)
    have hS3 : ∀ t : I, p (Seg3 (x, t)) ∈ 𝒰₁ b₁ := fun t ↦ by
      let y_t := p (HX_dom (x, unitInterval.symm t))
      obtain ⟨a_t, ha_t⟩ := hhYtrack y_t
      have hy_t_in : y_t ∈ 𝒰₂ a_t := by
        have h0 := ha_t 0; rw [hhY0 y_t] at h0; exact h0
      have hpg_in : p (g y_t) ∈ 𝒰₂ a_t := by
        have h1 := ha_t 1; rw [hhY1 y_t] at h1; exact h1
      exact hb₁ a_t ⟨y_t, hy_t_in, hS1 (unitInterval.symm t)⟩ hpg_in
    -- Both `𝒰₁ b₁` and `𝒰₁ b₂` contain `p (ψX (φX x))`, so `hstar₁` puts BOTH inside a single `𝒰 c`!
    obtain ⟨c, hc⟩ := hstar₁ b₁
    have hb₁_sub : 𝒰₁ b₁ ⊆ 𝒰 c := hc b₁ ⟨b₁, (h𝒰₁ b₁).2, (h𝒰₁ b₁).2⟩
    have hb₂_sub : 𝒰₁ b₂ ⊆ 𝒰 c := hc b₂ ⟨p (ψX (φX x)), hbase2, hS1_in_b₁ 1 |> fun h ↦ by rwa [hHX_dom1] at h⟩
    refine ⟨c, fun t ↦ ?_⟩
    exact concatH_mem Seg12 Seg3 hm123 (P := fun z ↦ p z ∈ 𝒰 c)
      (fun s ↦ concatH_mem HX_dom Seg2 hm12 (P := fun z ↦ p z ∈ 𝒰 c)
        (fun u ↦ hb₁_sub (hS1_in_b₁ u)) (fun u ↦ hb₂_sub (hS2 u)) s)
      (fun s ↦ hb₁_sub (hS3 s)) t

/-- **Haver's criterion for open restrictions.** Let `p : C(X, Y)` be a map between locally compact
ANRs such that `p.restrictPreimage U` is a homotopy equivalence for every open `U ⊆ Y`. Then every
restriction `p.restrictPreimage U` is a fine homotopy equivalence. -/
theorem isFineHomotopyEquivalence_of_restrictsToHomotopyEquivalences
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y]
    {p : C(X, Y)} (hX : IsAbsoluteNeighborhoodRetract X)
    (hY : IsAbsoluteNeighborhoodRetract Y)
    (hR : RestrictsToHomotopyEquivalences p) (U : Opens Y) :
    IsFineHomotopyEquivalence (p.restrictPreimage U) := by
  have : LocallyCompactSpace (preimageOpens p U) := (preimageOpens p U).isOpen.locallyCompactSpace
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  exact isFineHomotopyEquivalence_of_isNormedNeighborhoodRetract
    ((isNormedNeighborhoodRetract_of_locallyCompact_anr hX).openSubset (preimageOpens p U))
    ((isNormedNeighborhoodRetract_of_locallyCompact_anr hY).openSubset U)
    (restrictsToHomotopyEquivalences_restrictPreimage hR U)

/-- **HTT Proposition 7.3.6.6, input (2) ⇒ (1).** Let `p : C(X, Y)` be a proper map of locally
compact ANRs such that for every open subset `U ⊆ Y` the restriction `p⁻¹ U ⟶ U` is a homotopy
equivalence. Then `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence for every open `U ⊆ Y` and every
sheaf `F ∈ Shv(ULift Y)`. -/
theorem homotopyEquivalenceSectionsEquivalence : HomotopyEquivalenceSectionsEquivalence.{u} :=
  homotopyEquivalenceSectionsEquivalence_of_fineHomotopyEquivalence
    fun _ hX hY _ hR U ↦ isFineHomotopyEquivalence_of_restrictsToHomotopyEquivalences hX hY hR U

/-- **Cell-like maps of locally compact ANRs, with both (1) ⇒ (2) (from CW homotopy type) and
(2) ⇒ (1) discharged.** The equivalence of `cellLike_tfae` with `HomotopyEquivalenceSectionsEquivalence`
discharged unconditionally. -/
theorem cellLike_tfae_of_openSubsetsHaveCWHomotopyType_and_restriction
    (hCW : OpenSubsetsHaveCWHomotopyType.{u})
    (h₃₂ : CellLikeRestrictionHomotopyEquivalence.{u})
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] {p : C(X, Y)}
    (hX : IsAbsoluteNeighborhoodRetract X) (hY : IsAbsoluteNeighborhoodRetract Y)
    (hp : IsProperMap p) :
    [SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p)),
      RestrictsToHomotopyEquivalences p,
      ∀ y, HasTrivialSheafShape (ULift.{u + 1} (p ⁻¹' {y}))].TFAE :=
  cellLike_tfae_of_openSubsetsHaveCWHomotopyType hCW homotopyEquivalenceSectionsEquivalence h₃₂
    hX hY hp

end

end HigherToposTheory.CellLikeANRSections
