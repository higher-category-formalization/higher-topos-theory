module

import HigherToposTheory.Chapter7.CellLikeANRSections
import HigherToposTheory.Chapter7.CellLikeANRCWHomotopyType

/-!
# Cell-like sections equivalence for a sectionless interval-collapse map

The map `collapseUnitInterval : C(ℝ, ℝ)` collapsing `[0, 1]` to `0` and shifting `(1, ∞)` down by
`1` is a proper map between locally compact ANRs with varying fibres (`[0, 1]` over `0`, singletons
elsewhere) and **no continuous section**. Every open restriction `p⁻¹ U ⟶ U` is a homotopy
equivalence (homeomorphism when `0 ∉ U`, piecewise-linear homotopy inverse when `0 ∈ U`).

Applying `CellLikeANRSections.homotopyEquivalenceSectionsEquivalence` (HTT Proposition 7.3.6.6,
input (2) ⇒ (1)) shows unconditionally that:
- every restriction `p.restrictPreimage U` is a fine homotopy equivalence;
- `Γ(U, F) ⟶ Γ(p⁻¹ U, p^* F)` is an equivalence for every open `U ⊆ ℝ` and every sheaf `F`;
- `p^* : Shv(ULift ℝ) ⟶ Shv(ULift ℝ)` is fully faithful.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Topology Filter
open HigherToposTheory.FineHomotopySections
open HigherToposTheory.CellLikeANRSections
open scoped unitInterval Simplicial

namespace Examples.CellLikeANRSections

/-- Continuous map `ℝ → ℝ` collapsing `[0, 1]` to `0`: `x` for `x ≤ 0`, `0` for `0 ≤ x ≤ 1`,
and `x - 1` for `1 ≤ x`. -/
def collapseUnitInterval : C(ℝ, ℝ) :=
  ⟨fun x ↦ min x 0 + max (x - 1) 0,
    (continuous_id.min continuous_const).add
      ((continuous_id.sub continuous_const).max continuous_const)⟩

theorem collapseUnitInterval_of_le_zero {x : ℝ} (hx : x ≤ 0) :
    collapseUnitInterval x = x := by
  change min x 0 + max (x - 1) 0 = x
  rw [min_eq_left hx, max_eq_right (by linarith), add_zero]

theorem collapseUnitInterval_of_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    collapseUnitInterval x = 0 := by
  change min x 0 + max (x - 1) 0 = 0
  rw [min_eq_right h0, max_eq_right (by linarith), add_zero]

theorem collapseUnitInterval_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    collapseUnitInterval x = x - 1 := by
  change min x 0 + max (x - 1) 0 = x - 1
  rw [min_eq_right (by linarith), max_eq_left (by linarith), zero_add]

theorem collapseUnitInterval_preimage_zero :
    collapseUnitInterval ⁻¹' {0} = Set.Icc (0 : ℝ) 1 := by
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Icc]
  constructor
  · intro h
    constructor
    · by_contra hlt; push Not at hlt
      rw [collapseUnitInterval_of_le_zero hlt.le] at h; linarith
    · by_contra hgt; push Not at hgt
      rw [collapseUnitInterval_of_one_le hgt.le] at h; linarith
  · rintro ⟨h0, h1⟩; exact collapseUnitInterval_of_mem_Icc h0 h1

/-- `collapseUnitInterval` has **no continuous section**: any section must agree with `id` on
`(-∞, 0)` and with `(· + 1)` on `(0, ∞)`, contradicting continuity at `0`. -/
theorem not_exists_section_collapseUnitInterval :
    ¬ ∃ s : C(ℝ, ℝ), ∀ y, collapseUnitInterval (s y) = y := by
  rintro ⟨s, hs⟩
  have hneg : ∀ y < 0, s y = y := by
    intro y hy
    have hsy := hs y
    by_cases h0 : s y ≤ 0
    · rw [collapseUnitInterval_of_le_zero h0] at hsy; exact hsy
    · push Not at h0
      by_cases h1 : s y ≤ 1
      · rw [collapseUnitInterval_of_mem_Icc h0.le h1] at hsy; linarith
      · push Not at h1
        rw [collapseUnitInterval_of_one_le h1.le] at hsy; linarith
  have hpos : ∀ y > 0, s y = y + 1 := by
    intro y hy
    have hsy := hs y
    by_cases h0 : s y ≤ 0
    · rw [collapseUnitInterval_of_le_zero h0] at hsy; linarith
    · push Not at h0
      by_cases h1 : s y ≤ 1
      · rw [collapseUnitInterval_of_mem_Icc h0.le h1] at hsy; linarith
      · push Not at h1
        rw [collapseUnitInterval_of_one_le h1.le] at hsy; linarith
  have hL : Tendsto s (𝓝[<] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hneg y hy).symm)
  have hR : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun y : ℝ ↦ y + 1) (𝓝[>] (0 : ℝ)) (𝓝 (0 + 1)) :=
      ((continuous_id.add continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    rw [zero_add] at h1
    exact h1.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hpos y hy).symm)
  have hs0_L : s 0 = 0 := tendsto_nhds_unique
    (s.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hL
  have hs0_R : s 0 = 1 := tendsto_nhds_unique
    (s.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hR
  linarith

theorem isAbsoluteNeighborhoodRetract_real : IsAbsoluteNeighborhoodRetract ℝ :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ

theorem isProperMap_collapseUnitInterval : IsProperMap collapseUnitInterval := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨collapseUnitInterval.continuous, fun F y hy ↦ ?_⟩
  let K : Set ℝ := Set.Icc (-(|y| + 2)) (|y| + 2)
  have hmem : K ∈ F := by
    have hball : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y zero_lt_one
    filter_upwards [hy hball] with x hx
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
    have hbd : |collapseUnitInterval x| ≤ |y| + 1 := by
      have := abs_sub_abs_le_abs_sub (collapseUnitInterval x) y
      linarith
    rw [abs_le] at hbd
    constructor
    · by_cases h0 : x ≤ 0
      · rw [collapseUnitInterval_of_le_zero h0] at hbd; linarith
      · linarith [abs_nonneg y]
    · by_cases h1 : 1 ≤ x
      · rw [collapseUnitInterval_of_one_le h1] at hbd; linarith
      · linarith [abs_nonneg y]
  obtain ⟨x, _, hFx⟩ := isCompact_Icc.ultrafilter_le_nhds F (Filter.le_principal_iff.2 hmem)
  exact ⟨x, tendsto_nhds_unique ((collapseUnitInterval.continuous.tendsto x).mono_left hFx) hy, hFx⟩

/-- Every open restriction of `collapseUnitInterval` is a homotopy equivalence. -/
theorem restrictsToHomotopyEquivalences_collapseUnitInterval :
    RestrictsToHomotopyEquivalences collapseUnitInterval := by
  intro U
  by_cases h0 : (0 : ℝ) ∈ U
  · -- `0 ∈ U`: pick `ε > 0` with `(-2ε, 2ε) ⊆ U`, use piecewise-linear homotopy inverse jumping
    -- across `[0, ε]` from `0` to `1 + ε`.
    obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0
    let ε : ℝ := δ / 2
    have hεpos : 0 < ε := by positivity
    have hεlt : ε < δ := half_lt_self hδpos
    have hIcc_U : Set.Icc (0 : ℝ) ε ⊆ (U : Set ℝ) := fun y ⟨hy0, hyε⟩ ↦
      hδsub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hy0]; linarith)
    let q_fun (y : ℝ) : ℝ :=
      min y 0 + min (max y 0) ε * ((1 + ε) / ε) + max (y - ε) 0
    have hq_cont : Continuous q_fun :=
      ((continuous_id.min continuous_const).add
        (((continuous_id.max continuous_const).min continuous_const).mul continuous_const)).add
        ((continuous_id.sub continuous_const).max continuous_const)
    have hq_le0 : ∀ {y : ℝ}, y ≤ 0 → q_fun y = y := fun {y} hy ↦ by
      dsimp only [q_fun]
      rw [min_eq_left hy, max_eq_right hy, min_eq_left hεpos.le, zero_mul,
        max_eq_right (by linarith), add_zero, add_zero]
    have hq_mid : ∀ {y : ℝ}, 0 ≤ y → y ≤ ε → q_fun y = y * ((1 + ε) / ε) := fun {y} hy0 hyε ↦ by
      dsimp only [q_fun]
      rw [min_eq_right hy0, max_eq_left hy0, min_eq_left hyε, max_eq_right (by linarith),
        zero_add, add_zero]
    have hq_geε : ∀ {y : ℝ}, ε ≤ y → q_fun y = y + 1 := fun {y} hyε ↦ by
      dsimp only [q_fun]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hyε,
        max_eq_left (by linarith), zero_add, mul_div_cancel₀ _ hεpos.ne']
      ring
    have hq_in_pre : ∀ y : U, collapseUnitInterval (q_fun y.1) ∈ (U : Set ℝ) := by
      intro y
      by_cases hy0 : y.1 ≤ 0
      · rw [hq_le0 hy0, collapseUnitInterval_of_le_zero hy0]; exact y.2
      · push Not at hy0
        by_cases hyε : y.1 ≤ ε
        · rw [hq_mid hy0.le hyε]
          have hq0 : 0 ≤ y.1 * ((1 + ε) / ε) := by positivity
          have hq1 : y.1 * ((1 + ε) / ε) ≤ 1 + ε := by
            have := mul_le_mul_of_nonneg_right hyε (by positivity : 0 ≤ (1 + ε) / ε)
            rwa [mul_div_cancel₀ _ hεpos.ne'] at this
          by_cases h1 : y.1 * ((1 + ε) / ε) ≤ 1
          · rw [collapseUnitInterval_of_mem_Icc hq0 h1]; exact h0
          · push Not at h1
            rw [collapseUnitInterval_of_one_le h1.le]
            exact hIcc_U ⟨by linarith, by linarith⟩
        · push Not at hyε
          rw [hq_geε hyε.le, collapseUnitInterval_of_one_le (by linarith), add_sub_cancel_right]
          exact y.2
    let q : C((U : Set ℝ), (collapseUnitInterval ⁻¹' (U : Set ℝ))) :=
      ⟨fun y ↦ ⟨q_fun y.1, hq_in_pre y⟩,
        Continuous.subtype_mk (hq_cont.comp continuous_subtype_val) _⟩
    -- Straight-line homotopy `H_R : (p|_U ∘ q) ≃ id_U`.
    have hHR_mem (t : I) (y : U) :
        (1 - (t : ℝ)) * collapseUnitInterval (q_fun y.1) + (t : ℝ) * y.1 ∈ (U : Set ℝ) := by
      by_cases hy0 : y.1 ≤ 0
      · rw [hq_le0 hy0, collapseUnitInterval_of_le_zero hy0]
        have hEq : (1 - (t : ℝ)) * y.1 + (t : ℝ) * y.1 = y.1 := by ring
        rw [hEq]; exact y.2
      · push Not at hy0
        by_cases hyε : y.1 ≤ ε
        · have hpq : collapseUnitInterval (q_fun y.1) ∈ Set.Icc (0 : ℝ) ε := by
            rw [hq_mid hy0.le hyε]
            have hq0 : 0 ≤ y.1 * ((1 + ε) / ε) := by positivity
            have hq1 : y.1 * ((1 + ε) / ε) ≤ 1 + ε := by
              have := mul_le_mul_of_nonneg_right hyε (by positivity : 0 ≤ (1 + ε) / ε)
              rwa [mul_div_cancel₀ _ hεpos.ne'] at this
            by_cases h1 : y.1 * ((1 + ε) / ε) ≤ 1
            · rw [collapseUnitInterval_of_mem_Icc hq0 h1]; exact ⟨le_rfl, hεpos.le⟩
            · push Not at h1
              rw [collapseUnitInterval_of_one_le h1.le]; exact ⟨by linarith, by linarith⟩
          refine hIcc_U ⟨add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hpq.1) (mul_nonneg t.2.1 hy0.le), ?_⟩
          have h1 : (1 - (t : ℝ)) * collapseUnitInterval (q_fun y.1) ≤ (1 - (t : ℝ)) * ε :=
            mul_le_mul_of_nonneg_left hpq.2 (sub_nonneg.2 t.2.2)
          have h2 : (t : ℝ) * y.1 ≤ (t : ℝ) * ε := mul_le_mul_of_nonneg_left hyε t.2.1
          linarith
        · push Not at hyε
          rw [hq_geε hyε.le, collapseUnitInterval_of_one_le (by linarith), add_sub_cancel_right]
          have hEq : (1 - (t : ℝ)) * y.1 + (t : ℝ) * y.1 = y.1 := by ring
          rw [hEq]; exact y.2
    -- Straight-line homotopy `H_L : (q ∘ p|_U) ≃ id_{p⁻¹ U}`.
    have hHL_mem (t : I) (x : (collapseUnitInterval ⁻¹' (U : Set ℝ))) :
        collapseUnitInterval ((1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) + (t : ℝ) * x.1) ∈
          (U : Set ℝ) := by
      by_cases hx0 : x.1 ≤ 0
      · rw [collapseUnitInterval_of_le_zero hx0, hq_le0 hx0]
        have hEq : (1 - (t : ℝ)) * x.1 + (t : ℝ) * x.1 = x.1 := by ring
        rw [hEq]; exact x.2
      · push Not at hx0
        by_cases hx1ε : x.1 ≤ 1 + ε
        · have hpx : collapseUnitInterval x.1 ∈ Set.Icc (0 : ℝ) ε := by
            by_cases h1 : x.1 ≤ 1
            · rw [collapseUnitInterval_of_mem_Icc hx0.le h1]; exact ⟨le_rfl, hεpos.le⟩
            · push Not at h1
              rw [collapseUnitInterval_of_one_le h1.le]; exact ⟨by linarith, by linarith⟩
          have hqpx : q_fun (collapseUnitInterval x.1) ∈ Set.Icc (0 : ℝ) (1 + ε) := by
            rw [hq_mid hpx.1 hpx.2]
            refine ⟨mul_nonneg hpx.1 (div_nonneg (by linarith) hεpos.le), ?_⟩
            have := mul_le_mul_of_nonneg_right hpx.2 (by positivity : 0 ≤ (1 + ε) / ε)
            rwa [mul_div_cancel₀ _ hεpos.ne'] at this
          let z : ℝ := (1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) + (t : ℝ) * x.1
          have hz0 : 0 ≤ z := add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) hqpx.1)
            (mul_nonneg t.2.1 hx0.le)
          have hz1ε : z ≤ 1 + ε := by
            have h1 : (1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) ≤ (1 - (t : ℝ)) * (1 + ε) :=
              mul_le_mul_of_nonneg_left hqpx.2 (sub_nonneg.2 t.2.2)
            have h2 : (t : ℝ) * x.1 ≤ (t : ℝ) * (1 + ε) := mul_le_mul_of_nonneg_left hx1ε t.2.1
            dsimp only [z]; linarith
          by_cases hz1 : z ≤ 1
          · rw [collapseUnitInterval_of_mem_Icc hz0 hz1]; exact h0
          · push Not at hz1
            rw [collapseUnitInterval_of_one_le hz1.le]
            exact hIcc_U ⟨by linarith, by linarith⟩
        · push Not at hx1ε
          have hx1 : 1 ≤ x.1 := by linarith
          have hpx_ge : ε ≤ collapseUnitInterval x.1 := by
            rw [collapseUnitInterval_of_one_le hx1]; linarith
          rw [hq_geε hpx_ge, collapseUnitInterval_of_one_le hx1]
          have hEq : (1 - (t : ℝ)) * (x.1 - 1 + 1) + (t : ℝ) * x.1 = x.1 := by ring
          rw [hEq]; exact x.2
    refine ⟨{
      toFun := collapseUnitInterval.restrictPreimage U
      invFun := q
      left_inv := ⟨{
        toFun := fun z ↦ ⟨(1 - (z.1 : ℝ)) * q_fun (collapseUnitInterval z.2.1) + (z.1 : ℝ) * z.2.1,
          hHL_mem z.1 z.2⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (hq_cont.comp (collapseUnitInterval.continuous.comp
              (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun x ↦ Subtype.ext (by simp [q]; rfl)
        map_one_left := fun x ↦ Subtype.ext (by simp) }⟩
      right_inv := ⟨{
        toFun := fun z ↦ ⟨(1 - (z.1 : ℝ)) * collapseUnitInterval (q_fun z.2.1) + (z.1 : ℝ) * z.2.1,
          hHR_mem z.1 z.2⟩
        continuous_toFun := Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (collapseUnitInterval.continuous.comp (hq_cont.comp
              (continuous_subtype_val.comp continuous_snd)))).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (continuous_subtype_val.comp continuous_snd))) _
        map_zero_left := fun y ↦ Subtype.ext (by simp [q]; rfl)
        map_one_left := fun y ↦ Subtype.ext (by simp) }⟩ }, rfl⟩
  · -- `0 ∉ U`: `collapseUnitInterval.restrictPreimage U` is a homeomorphism!
    let inv_fun (y : U) : ℝ := if y.1 < 0 then y.1 else y.1 + 1
    have hinv_cont : Continuous inv_fun := by
      let C1 : Set U := { y | y.1 ≤ 0 }
      let C2 : Set U := { y | 0 ≤ y.1 }
      have hC1 : IsClosed C1 := isClosed_le continuous_subtype_val continuous_const
      have hC2 : IsClosed C2 := isClosed_le continuous_const continuous_subtype_val
      have hcov : C1 ∪ C2 = Set.univ := by ext y; simp [C1, C2, le_total]
      have hc1 : ContinuousOn inv_fun C1 :=
        continuous_subtype_val.continuousOn.congr fun y hy ↦ by
          dsimp only [inv_fun]
          have hlt : y.1 < 0 := lt_of_le_of_ne hy fun heq ↦ h0 (heq ▸ y.2)
          split_ifs; rfl
      have hc2 : ContinuousOn inv_fun C2 :=
        (continuous_subtype_val.add continuous_const).continuousOn.congr fun y hy ↦ by
          dsimp only [inv_fun]
          have hnot : ¬(y.1 < 0) := not_lt_of_ge hy
          split_ifs; rfl
      rw [← continuousOn_univ, ← hcov]
      exact hc1.union_of_isClosed hc2 hC1 hC2
    have hinv_mem (y : U) : collapseUnitInterval (inv_fun y) = y.1 := by
      dsimp only [inv_fun]; split_ifs with hlt
      · exact collapseUnitInterval_of_le_zero hlt.le
      · push Not at hlt
        rw [collapseUnitInterval_of_one_le (by linarith)]; ring
    have hinv_pre (y : U) : collapseUnitInterval (inv_fun y) ∈ (U : Set ℝ) := by
      rw [hinv_mem y]; exact y.2
    let invM : C((U : Set ℝ), (collapseUnitInterval ⁻¹' (U : Set ℝ))) :=
      ⟨fun y ↦ ⟨inv_fun y, hinv_pre y⟩, Continuous.subtype_mk hinv_cont hinv_pre⟩
    have hleft : invM.comp (collapseUnitInterval.restrictPreimage U) = ContinuousMap.id _ := by
      ext x
      change inv_fun ⟨collapseUnitInterval x.1, x.2⟩ = x.1
      dsimp only [inv_fun]; split_ifs with hlt
      · by_cases hx0 : x.1 ≤ 0
        · exact collapseUnitInterval_of_le_zero hx0
        · push Not at hx0
          by_cases hx1 : x.1 ≤ 1
          · rw [collapseUnitInterval_of_mem_Icc hx0.le hx1] at hlt; linarith
          · push Not at hx1
            rw [collapseUnitInterval_of_one_le hx1.le] at hlt; linarith
      · push Not at hlt
        by_cases hx0 : x.1 ≤ 0
        · rw [collapseUnitInterval_of_le_zero hx0] at hlt
          have hx_zero : x.1 = 0 := le_antisymm hx0 hlt
          exfalso; apply h0
          have hx2 : collapseUnitInterval x.1 ∈ (U : Set ℝ) := x.2
          rwa [hx_zero, collapseUnitInterval_of_le_zero le_rfl] at hx2
        · push Not at hx0
          by_cases hx1 : x.1 ≤ 1
          · exfalso; apply h0
            have hx2 : collapseUnitInterval x.1 ∈ (U : Set ℝ) := x.2
            rwa [collapseUnitInterval_of_mem_Icc hx0.le hx1] at hx2
          · push Not at hx1
            rw [collapseUnitInterval_of_one_le hx1.le]; ring
    have hright : (collapseUnitInterval.restrictPreimage U).comp invM = ContinuousMap.id _ := by
      ext y; exact hinv_mem y
    refine ⟨{
      toFun := collapseUnitInterval.restrictPreimage U
      invFun := invM
      left_inv := by rw [hleft]
      right_inv := by rw [hright] }, rfl⟩

/-- Every open restriction of `collapseUnitInterval` is a fine homotopy equivalence. -/
theorem isFineHomotopyEquivalence_collapseUnitInterval (U : Opens ℝ) :
    IsFineHomotopyEquivalence (collapseUnitInterval.restrictPreimage U) :=
  isFineHomotopyEquivalence_of_restrictsToHomotopyEquivalences
    isAbsoluteNeighborhoodRetract_real isAbsoluteNeighborhoodRetract_real
    restrictsToHomotopyEquivalences_collapseUnitInterval U

/-- Unconditional sections equivalence for the sectionless map `collapseUnitInterval` on every
open subset `U ⊆ ℝ` and every sheaf of spaces `F`. -/
theorem isSectionsEquivalence_collapseUnitInterval (U : Opens ℝ) (F) :
    IsSectionsEquivalence collapseUnitInterval U F :=
  homotopyEquivalenceSectionsEquivalence collapseUnitInterval
    isAbsoluteNeighborhoodRetract_real isAbsoluteNeighborhoodRetract_real
    isProperMap_collapseUnitInterval restrictsToHomotopyEquivalences_collapseUnitInterval U F

/-- Unconditional full faithfulness of `p^* : Shv(ULift ℝ) ⟶ Shv(ULift ℝ)` for the sectionless
interval-collapse map `collapseUnitInterval`. -/
theorem isFullyFaithful_sheafPullback_collapseUnitInterval :
    SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{0, 1} collapseUnitInterval)) :=
  (isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence collapseUnitInterval).2
    isSectionsEquivalence_collapseUnitInterval

-- The tested restriction includes the nontrivial fiber and both nonconstant branches.
example :
    IsHomotopyEquivalence
      (collapseUnitInterval.restrictPreimage (Set.Ioo (-1) 1)) :=
  restrictsToHomotopyEquivalences_of_isFullyFaithful_locallyCompact_anr
    isAbsoluteNeighborhoodRetract_real isAbsoluteNeighborhoodRetract_real
    isFullyFaithful_sheafPullback_collapseUnitInterval ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩

end Examples.CellLikeANRSections
