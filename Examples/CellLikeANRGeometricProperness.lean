module

import HigherToposTheory.Chapter7.CellLikeANRGeometricProperness
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import Mathlib.Topology.TietzeExtension

/-!
# Literal cell-like geometric morphism witnesses for proper maps of locally compact ANRs

Concrete, moving, non-homeomorphic witnesses exercising
`HigherToposTheory.Chapter7.CellLikeANRGeometricProperness`:

1. **Sectionless interval-collapse map (`collapseUnitInterval : C(ℝ, ℝ)`):** collapses `[0, 1]` to
   `0` and shifts `(1, ∞)` down by `1`. It is a proper map between non-compact locally compact ANRs
   with varying fibres (`[0, 1]` over `0`, singletons elsewhere) and no continuous section. Every
   open restriction is a homotopy equivalence, so `isToposCellLike_of_restrictsToHomotopyEquivalences`
   unconditionally certifies literal `IsToposCellLike IsProperGeometricMorphism` on
   `sheafGeometricMorphism (uliftContinuousMap collapseUnitInterval)`.
2. **Infinite-dimensional Hilbert cube projection (`Prod.fst : C((ℕ → I) × I, ℕ → I)`):** a proper
   map between infinite-dimensional compact ANRs where finite-dimensional HTT Corollary 7.3.6.5 does
   not apply. Every fibre is homeomorphic to `I` and hence has trivial sheaf shape, so
   `isToposCellLike_of_hasTrivialSheafShape_fibre` unconditionally certifies literal
   `IsToposCellLike IsProperGeometricMorphism` on the sheaf geometric morphism.
3. **Surjective proper non-example (`doubleCover : C(ℝ × Bool, ℝ)`):** the 2-sheeted trivial cover
   is a surjective proper map of locally compact ANRs, so its geometric morphism is proper
   (`IsProperGeometricMorphism`), yet it is **not** cell-like (`¬ IsToposCellLike
   IsProperGeometricMorphism`) because its fibres are homeomorphic to `Bool` and fail to have
   trivial sheaf shape.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Topology Filter
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeANRGeometricProperness
open scoped unitInterval Simplicial

namespace Examples.CellLikeANRGeometricProperness

noncomputable section

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

private theorem anr_real : IsAbsoluteNeighborhoodRetract ℝ :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ

private theorem anr_hilbertCube : IsAbsoluteNeighborhoodRetract (ℕ → I) :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℕ → I)

private theorem anr_hilbertCubeProdI : IsAbsoluteNeighborhoodRetract ((ℕ → I) × I) :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension ((ℕ → I) × I)

/-! ### 1. Sectionless interval-collapse map `collapseUnitInterval : C(ℝ, ℝ)` -/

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

/-- `collapseUnitInterval` is not a homeomorphism (in fact it is not injective, collapsing `[0, 1]`
to `0`). -/
theorem not_injective_collapseUnitInterval : ¬ Function.Injective collapseUnitInterval := fun h ↦ by
  have h01 : collapseUnitInterval 0 = collapseUnitInterval 1 := by
    rw [collapseUnitInterval_of_mem_Icc le_rfl zero_le_one,
      collapseUnitInterval_of_mem_Icc zero_le_one le_rfl]
  exact zero_ne_one (h h01)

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
  · obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.1 U.isOpen 0 h0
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
    have hq_le0 {y : ℝ} (hy : y ≤ 0) : q_fun y = y := by
      dsimp only [q_fun]
      rw [min_eq_left hy, max_eq_right hy, min_eq_left hεpos.le, zero_mul, add_zero,
        max_eq_right (by linarith), add_zero]
    have hq_mid {y : ℝ} (hy0 : 0 ≤ y) (hyε : y ≤ ε) : q_fun y = y * ((1 + ε) / ε) := by
      dsimp only [q_fun]
      rw [min_eq_right hy0, max_eq_left hy0, min_eq_left hyε, zero_add,
        max_eq_right (by linarith), add_zero]
    have hq_geε {y : ℝ} (hy : ε ≤ y) : q_fun y = y + 1 := by
      dsimp only [q_fun]
      rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_right hy, zero_add,
        max_eq_left (by linarith), mul_div_cancel₀ _ hεpos.ne']
      ring
    have hq_in_pre : ∀ y : U, collapseUnitInterval (q_fun y.1) ∈ (U : Set ℝ) := by
      intro y
      by_cases hy0 : y.1 ≤ 0
      · rw [hq_le0 hy0, collapseUnitInterval_of_le_zero hy0]; exact y.2
      · push Not at hy0
        by_cases hyε : y.1 < ε
        · rw [hq_mid hy0.le hyε.le]
          have hq0 : 0 ≤ y.1 * ((1 + ε) / ε) := by positivity
          have hqle : y.1 * ((1 + ε) / ε) ≤ 1 + ε := by
            calc y.1 * ((1 + ε) / ε) ≤ ε * ((1 + ε) / ε) := by
                  gcongr
              _ = 1 + ε := mul_div_cancel₀ _ hεpos.ne'
          by_cases h1 : y.1 * ((1 + ε) / ε) ≤ 1
          · rw [collapseUnitInterval_of_mem_Icc hq0 h1]; exact h0
          · push Not at h1
            rw [collapseUnitInterval_of_one_le h1.le]
            exact hIcc_U ⟨by linarith, by linarith⟩
        · push Not at hyε
          rw [hq_geε hyε, collapseUnitInterval_of_one_le (by linarith), add_sub_cancel_right]
          exact y.2
    let q : C((U : Set ℝ), (collapseUnitInterval ⁻¹' (U : Set ℝ))) :=
      ⟨fun y ↦ ⟨q_fun y.1, hq_in_pre y⟩, (hq_cont.comp continuous_subtype_val).subtype_mk _⟩
    have hHR_mem (t : I) (y : U) :
        (1 - (t : ℝ)) * collapseUnitInterval (q_fun y.1) + (t : ℝ) * y.1 ∈ (U : Set ℝ) := by
      by_cases hy0 : y.1 ≤ 0
      · rw [hq_le0 hy0, collapseUnitInterval_of_le_zero hy0]
        have heq : (1 - (t : ℝ)) * y.1 + (t : ℝ) * y.1 = y.1 := by ring
        rw [heq]; exact y.2
      · push Not at hy0
        by_cases hyε : y.1 < ε
        · have hpq : collapseUnitInterval (q_fun y.1) ∈ Set.Icc (0 : ℝ) ε := by
            rw [hq_mid hy0.le hyε.le]
            have hq0 : 0 ≤ y.1 * ((1 + ε) / ε) := by positivity
            have hqle : y.1 * ((1 + ε) / ε) ≤ 1 + ε := by
              calc y.1 * ((1 + ε) / ε) ≤ ε * ((1 + ε) / ε) := by gcongr
                _ = 1 + ε := mul_div_cancel₀ _ hεpos.ne'
            by_cases h1 : y.1 * ((1 + ε) / ε) ≤ 1
            · rw [collapseUnitInterval_of_mem_Icc hq0 h1]; exact ⟨le_rfl, hεpos.le⟩
            · push Not at h1
              rw [collapseUnitInterval_of_one_le h1.le]; exact ⟨by linarith, by linarith⟩
          have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have h1 : (1 - (t : ℝ)) * collapseUnitInterval (q_fun y.1) ≤ (1 - (t : ℝ)) * ε :=
            mul_le_mul_of_nonneg_left hpq.2 (by linarith)
          have h2 : (t : ℝ) * y.1 ≤ (t : ℝ) * ε := mul_le_mul_of_nonneg_left hyε.le ht0
          exact hIcc_U ⟨by nlinarith [hpq.1], by linarith⟩
        · push Not at hyε
          rw [hq_geε hyε, collapseUnitInterval_of_one_le (by linarith), add_sub_cancel_right]
          have heq : (1 - (t : ℝ)) * y.1 + (t : ℝ) * y.1 = y.1 := by ring
          rw [heq]; exact y.2
    have hHL_mem (t : I) (x : (collapseUnitInterval ⁻¹' (U : Set ℝ))) :
        collapseUnitInterval ((1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) + (t : ℝ) * x.1) ∈
          (U : Set ℝ) := by
      by_cases hx0 : x.1 ≤ 0
      · rw [collapseUnitInterval_of_le_zero hx0, hq_le0 hx0]
        have heq : (1 - (t : ℝ)) * x.1 + (t : ℝ) * x.1 = x.1 := by ring
        rw [heq, collapseUnitInterval_of_le_zero hx0]
        have hx2 := x.2
        rwa [Set.mem_preimage, collapseUnitInterval_of_le_zero hx0] at hx2
      · push Not at hx0
        by_cases hx1 : x.1 < 1 + ε
        · have hpx : collapseUnitInterval x.1 ∈ Set.Icc (0 : ℝ) ε := by
            by_cases h1 : x.1 ≤ 1
            · rw [collapseUnitInterval_of_mem_Icc hx0.le h1]; exact ⟨le_rfl, hεpos.le⟩
            · push Not at h1
              rw [collapseUnitInterval_of_one_le h1.le]; exact ⟨by linarith, by linarith⟩
          have hqpx : q_fun (collapseUnitInterval x.1) ∈ Set.Icc (0 : ℝ) (1 + ε) := by
            rw [hq_mid hpx.1 hpx.2]
            refine ⟨mul_nonneg hpx.1 (by positivity), ?_⟩
            calc collapseUnitInterval x.1 * ((1 + ε) / ε) ≤ ε * ((1 + ε) / ε) := by
                  exact mul_le_mul_of_nonneg_right hpx.2 (by positivity)
              _ = 1 + ε := mul_div_cancel₀ _ hεpos.ne'
          let z : ℝ := (1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) + (t : ℝ) * x.1
          have ht0 : (0 : ℝ) ≤ t := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
          have hz0 : 0 ≤ z := by dsimp only [z]; nlinarith [hqpx.1]
          have hzle : z ≤ 1 + ε := by
            have h1 : (1 - (t : ℝ)) * q_fun (collapseUnitInterval x.1) ≤ (1 - (t : ℝ)) * (1 + ε) :=
              mul_le_mul_of_nonneg_left hqpx.2 (by linarith)
            have h2 : (t : ℝ) * x.1 ≤ (t : ℝ) * (1 + ε) := mul_le_mul_of_nonneg_left hx1.le ht0
            dsimp only [z]; linarith
          change collapseUnitInterval z ∈ (U : Set ℝ)
          by_cases hz1 : z ≤ 1
          · rw [collapseUnitInterval_of_mem_Icc hz0 hz1]; exact h0
          · push Not at hz1
            rw [collapseUnitInterval_of_one_le hz1.le]
            exact hIcc_U ⟨by linarith, by linarith⟩
        · push Not at hx1
          have hx1' : 1 ≤ x.1 := by linarith
          have hpx_ge : ε ≤ collapseUnitInterval x.1 := by
            rw [collapseUnitInterval_of_one_le hx1']; linarith
          rw [hq_geε hpx_ge, collapseUnitInterval_of_one_le hx1']
          have heq : (1 - (t : ℝ)) * (x.1 - 1 + 1) + (t : ℝ) * x.1 = x.1 := by ring
          rw [heq]
          exact x.2
    refine ⟨{
      toFun := collapseUnitInterval.restrictPreimage U
      invFun := q
      left_inv := ⟨{
        toFun := fun z ↦ ⟨(1 - (z.1 : ℝ)) * q_fun (collapseUnitInterval z.2.1) + (z.1 : ℝ) * z.2.1,
          hHL_mem z.1 z.2⟩
        continuous_toFun := by
          have ht : Continuous (fun z : I × (collapseUnitInterval ⁻¹' (U : Set ℝ)) ↦ (z.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hx : Continuous (fun z : I × (collapseUnitInterval ⁻¹' (U : Set ℝ)) ↦ z.2.1) :=
            continuous_subtype_val.comp continuous_snd
          exact (((continuous_const.sub ht).mul
            (hq_cont.comp (collapseUnitInterval.continuous.comp hx))).add (ht.mul hx)).subtype_mk _
        map_zero_left := fun x ↦ Subtype.ext (by simp [q]; rfl)
        map_one_left := fun x ↦ Subtype.ext (by simp) }⟩
      right_inv := ⟨{
        toFun := fun z ↦ ⟨(1 - (z.1 : ℝ)) * collapseUnitInterval (q_fun z.2.1) + (z.1 : ℝ) * z.2.1,
          hHR_mem z.1 z.2⟩
        continuous_toFun := by
          have ht : Continuous (fun z : I × U ↦ (z.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hy : Continuous (fun z : I × U ↦ z.2.1) :=
            continuous_subtype_val.comp continuous_snd
          exact (((continuous_const.sub ht).mul
            (collapseUnitInterval.continuous.comp (hq_cont.comp hy))).add
              (ht.mul hy)).subtype_mk _
        map_zero_left := fun y ↦ Subtype.ext (by simp [q]; rfl)
        map_one_left := fun y ↦ Subtype.ext (by simp) }⟩ }, rfl⟩
  · -- `0 ∉ U`: `collapseUnitInterval.restrictPreimage U` is a homeomorphism.
    let inv_fun (y : U) : ℝ := if y.1 < 0 then y.1 else y.1 + 1
    have hinv_cont : Continuous inv_fun := by
      rw [continuous_iff_continuousAt]
      intro y
      have hne : y.1 ≠ 0 := fun heq ↦ h0 (heq ▸ y.2)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hev : ∀ᶠ z : U in 𝓝 y, inv_fun z = z.1 := by
          have hopen : IsOpen ((Subtype.val : U → ℝ) ⁻¹' Set.Iio 0) :=
            isOpen_Iio.preimage continuous_subtype_val
          filter_upwards [hopen.mem_nhds hlt] with z hz
          have hz' : z.1 < 0 := hz
          simp [inv_fun, hz']
        exact continuous_subtype_val.continuousAt.congr (hev.mono fun _ h ↦ h.symm)
      · have hev : ∀ᶠ z : U in 𝓝 y, inv_fun z = z.1 + 1 := by
          have hopen : IsOpen ((Subtype.val : U → ℝ) ⁻¹' Set.Ioi 0) :=
            isOpen_Ioi.preimage continuous_subtype_val
          filter_upwards [hopen.mem_nhds hgt] with z hz
          simp [inv_fun, not_lt.2 hz.le]
        exact (continuous_subtype_val.add continuous_const).continuousAt.congr
          (hev.mono fun _ h ↦ h.symm)
    have hinv_mem (y : U) : collapseUnitInterval (inv_fun y) = y.1 := by
      dsimp only [inv_fun]; split_ifs with hlt
      · exact collapseUnitInterval_of_le_zero hlt.le
      · push Not at hlt; rw [collapseUnitInterval_of_one_le (by linarith)]; ring
    have hinv_pre (y : U) : collapseUnitInterval (inv_fun y) ∈ (U : Set ℝ) := by
      rw [hinv_mem]; exact y.2
    let invM : C((U : Set ℝ), (collapseUnitInterval ⁻¹' (U : Set ℝ))) :=
      ⟨fun y ↦ ⟨inv_fun y, hinv_pre y⟩, hinv_cont.subtype_mk _⟩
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
          have hx2 : collapseUnitInterval x.1 ∈ (U : Set ℝ) := x.2
          rw [hx_zero, collapseUnitInterval_of_le_zero le_rfl] at hx2
          exact absurd hx2 h0
        · push Not at hx0
          by_cases hx1 : x.1 ≤ 1
          · have hx2 : collapseUnitInterval x.1 ∈ (U : Set ℝ) := x.2
            rw [collapseUnitInterval_of_mem_Icc hx0.le hx1] at hx2
            exact absurd hx2 h0
          · push Not at hx1
            rw [collapseUnitInterval_of_one_le hx1.le]; ring
    have hright : (collapseUnitInterval.restrictPreimage U).comp invM = ContinuousMap.id _ := by
      ext y; exact hinv_mem y
    refine ⟨{
      toFun := collapseUnitInterval.restrictPreimage U
      invFun := invM
      left_inv := by rw [hleft]
      right_inv := by rw [hright] }, rfl⟩

/-- Unconditional geometric properness of `sheafGeometricMorphism (uliftContinuousMap
collapseUnitInterval)` via HTT Theorem 7.3.1.16. -/
theorem isProperGeometricMorphism_collapseUnitInterval :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} collapseUnitInterval)) :=
  isProperGeometricMorphism_of_isProperMap_of_isAbsoluteNeighborhoodRetract
    anr_real isProperMap_collapseUnitInterval

/-- **Unconditional literal cell-likeness (`IsToposCellLike IsProperGeometricMorphism`)** of the
non-homeomorphic, sectionless interval-collapse map `collapseUnitInterval : C(ℝ, ℝ)`. -/
theorem isToposCellLike_collapseUnitInterval :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} collapseUnitInterval)) :=
  isToposCellLike_of_restrictsToHomotopyEquivalences
    anr_real anr_real isProperMap_collapseUnitInterval
    restrictsToHomotopyEquivalences_collapseUnitInterval

/-- Unconditional `(1) ⇒ (3)` on `collapseUnitInterval`: every fibre (in particular `[0, 1]` over
`0`) has trivial sheaf shape. -/
theorem hasTrivialSheafShape_fibre_collapseUnitInterval (y : ℝ) :
    HasTrivialSheafShape (ULift.{1} (collapseUnitInterval ⁻¹' {y})) :=
  hasTrivialSheafShape_fibre_of_isToposCellLike
    anr_real anr_real isProperMap_collapseUnitInterval isToposCellLike_collapseUnitInterval y

/-- Equivalence of literal `IsToposCellLike IsProperGeometricMorphism` and `IsToposCellLikeMap` on
`collapseUnitInterval`. -/
theorem isToposCellLikeMap_collapseUnitInterval :
    IsToposCellLikeMap collapseUnitInterval :=
  (isToposCellLike_sheafGeometricMorphism_iff_isToposCellLikeMap_of_isAbsoluteNeighborhoodRetract
    anr_real isProperMap_collapseUnitInterval).1 isToposCellLike_collapseUnitInterval

/-- The cell-like property of the interval collapse gives homotopy equivalences on all open
restrictions. -/
example :
    RestrictsToHomotopyEquivalences collapseUnitInterval :=
  ((isToposCellLike_tfae_locallyCompact_anr
    anr_real anr_real isProperMap_collapseUnitInterval).out 1 2).1
    isToposCellLike_collapseUnitInterval

/-! ### 2. Infinite-dimensional Hilbert cube projection `Prod.fst : C((ℕ → I) × I, ℕ → I)` -/

/-- Projection from the Hilbert cube times `I` onto the Hilbert cube `ℕ → I` (an infinite-dimensional
compact ANR where finite-dimensional HTT Corollary 7.3.6.5 does not apply). -/
abbrev hilbertCubeProjection : C((ℕ → I) × I, ℕ → I) := ContinuousMap.fst

theorem isProperMap_hilbertCubeProjection : IsProperMap hilbertCubeProjection :=
  isProperMap_fst_of_compactSpace

/-- Each fibre of `hilbertCubeProjection` is homeomorphic to `I`, hence has trivial sheaf shape. -/
theorem hasTrivialSheafShape_fibre_hilbertCubeProjection (y : ℕ → I) :
    HasTrivialSheafShape (ULift.{1} (hilbertCubeProjection ⁻¹' {y})) := by
  let e : (hilbertCubeProjection ⁻¹' {y}) ≃ₜ I :=
    { toFun := fun p ↦ p.1.2
      invFun := fun t ↦ ⟨(y, t), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact ((isToposCellLikeMap_of_homeomorph e).hasTrivialSheafShape_iff).2
    hasTrivialSheafShape_unitInterval

/-- **Unconditional literal cell-likeness (`(3) ⇒ (1)`) on the infinite-dimensional Hilbert cube:**
`hilbertCubeProjection` induces a literal cell-like geometric morphism
(`IsToposCellLike IsProperGeometricMorphism`). -/
theorem isToposCellLike_hilbertCubeProjection :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} hilbertCubeProjection)) :=
  isToposCellLike_of_hasTrivialSheafShape_fibre
    anr_hilbertCubeProdI anr_hilbertCube isProperMap_hilbertCubeProjection
    hasTrivialSheafShape_fibre_hilbertCubeProjection

/-! ### 3. Surjective proper non-example: 2-sheeted trivial cover `ℝ × Bool → ℝ` -/

/-- The 2-sheeted trivial cover `ℝ × Bool ⟶ ℝ`. -/
abbrev doubleCover : C(ℝ × Bool, ℝ) := ContinuousMap.fst

theorem isProperMap_doubleCover : IsProperMap doubleCover :=
  isProperMap_fst_of_compactSpace

theorem anr_realProdBool : IsAbsoluteNeighborhoodRetract (ℝ × Bool) := by
  refine ⟨inferInstance, fun M _ i hi ↦ ?_⟩
  let sF : Set M := i '' (Set.univ ×ˢ ({false} : Set Bool))
  let sT : Set M := i '' (Set.univ ×ˢ ({true} : Set Bool))
  have hsF_closed : IsClosed sF :=
    hi.isClosedMap _ (isClosed_univ.prod (isClosed_discrete _))
  have hsT_closed : IsClosed sT :=
    hi.isClosedMap _ (isClosed_univ.prod (isClosed_discrete _))
  have hdisj : Disjoint sF sT := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨x₁, b₁⟩, ⟨-, hb₁⟩, rfl⟩ ⟨⟨x₂, b₂⟩, ⟨-, hb₂⟩, hEq⟩
    dsimp only at hb₁ hb₂
    have hpair := hi.injective hEq
    have hbb : b₂ = b₁ := congrArg Prod.snd hpair
    rw [Set.mem_singleton_iff.1 hb₁, Set.mem_singleton_iff.1 hb₂] at hbb
    exact Bool.noConfusion hbb
  obtain ⟨UF, UT, hUF_open, hUT_open, hsF_sub, hsT_sub, hU_disj⟩ :=
    normal_separation hsF_closed hsT_closed hdisj
  let e := hi.isEmbedding.toHomeomorph
  let fstRange : C(Set.range i, ℝ) :=
    ⟨fun z ↦ (e.symm z).1, continuous_fst.comp e.symm.continuous⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hi.isClosed_range fstRange
  let U : Set M := UF ∪ UT
  have hU_open : IsOpen U := hUF_open.union hUT_open
  have hrange_sub : Set.range i ⊆ U := by
    rintro _ ⟨⟨x, b⟩, rfl⟩
    cases b
    · exact Or.inl (hsF_sub ⟨(x, false), ⟨trivial, rfl⟩, rfl⟩)
    · exact Or.inr (hsT_sub ⟨(x, true), ⟨trivial, rfl⟩, rfl⟩)
  classical
  let rBool : U → Bool := fun z ↦ if z.1 ∈ UT then true else false
  have hrBool_cont : Continuous rBool := by
    rw [continuous_iff_continuousAt]
    intro z
    rcases z.2 with hzF | hzT
    · have hopen : IsOpen ((Subtype.val : U → M) ⁻¹' UF) := hUF_open.preimage continuous_subtype_val
      have hev : ∀ᶠ w : U in 𝓝 z, rBool w = false := by
        filter_upwards [hopen.mem_nhds hzF] with w hw
        have hnot : w.1 ∉ UT := Set.disjoint_left.1 hU_disj hw
        simp [rBool, hnot]
      exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
    · have hopen : IsOpen ((Subtype.val : U → M) ⁻¹' UT) := hUT_open.preimage continuous_subtype_val
      have hev : ∀ᶠ w : U in 𝓝 z, rBool w = true := by
        filter_upwards [hopen.mem_nhds hzT] with w hw
        have hw' : w.1 ∈ UT := hw
        simp [rBool, hw']
      exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
  let r : C(U, ℝ × Bool) :=
    ⟨fun z ↦ (g z.1, rBool z), (g.continuous.comp continuous_subtype_val).prodMk hrBool_cont⟩
  refine ⟨U, hU_open, hrange_sub, r, fun ⟨x, b⟩ hx ↦ ?_⟩
  have hg_eq : g (i (x, b)) = x := by
    have h := congrArg (fun f : C(Set.range i, ℝ) ↦ f (e (x, b))) hg
    simpa [fstRange, e] using h
  refine Prod.ext hg_eq ?_
  dsimp only [r, ContinuousMap.coe_mk, rBool]
  cases b
  · have hmemF : i (x, false) ∈ UF := hsF_sub ⟨(x, false), ⟨trivial, rfl⟩, rfl⟩
    have hnot : i (x, false) ∉ UT := Set.disjoint_left.1 hU_disj hmemF
    simp [hnot]
  · have hmemT : i (x, true) ∈ UT := hsT_sub ⟨(x, true), ⟨trivial, rfl⟩, rfl⟩
    simp [hmemT]

/-- The 2-sheeted cover `doubleCover : C(ℝ × Bool, ℝ)` induces a **proper** geometric morphism,
yet is **not** cell-like because its fibres are disconnected (`Bool`). -/
theorem isProperGeometricMorphism_and_not_isToposCellLike_doubleCover :
    IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} doubleCover)) ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} doubleCover)) := by
  refine ⟨isProperGeometricMorphism_of_isProperMap_of_isAbsoluteNeighborhoodRetract
    anr_realProdBool isProperMap_doubleCover, fun hCell ↦ ?_⟩
  have hFib : HasTrivialSheafShape (ULift.{1} (doubleCover ⁻¹' {(0 : ℝ)})) :=
    hasTrivialSheafShape_fibre_of_isToposCellLike
      anr_realProdBool anr_real isProperMap_doubleCover hCell 0
  let e : (doubleCover ⁻¹' {(0 : ℝ)}) ≃ₜ Bool :=
    { toFun := fun p ↦ p.1.2
      invFun := fun b ↦ ⟨(0, b), rfl⟩
      left_inv := fun p ↦ Subtype.ext (Prod.ext p.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact not_hasTrivialSheafShape_bool
    (((isToposCellLikeMap_of_homeomorph e).hasTrivialSheafShape_iff).1 hFib)

end

end Examples.CellLikeANRGeometricProperness
