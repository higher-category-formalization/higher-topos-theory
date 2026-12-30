module

public import HigherToposTheory.Chapter7.NormalizedRealCoarsening
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Algebra.Ring.Basic

import Mathlib.Order.Hom.WithTopBot

/-!
# Calibration of additive valuations by a topologically nilpotent parameter

Suppose an additive valuation takes values in `WithTop G`, where `G` is an ordered additive
abelian group. If every strict valuation ball is open and powers of a parameter converge to
zero, its finite value is a positive strong order unit. The existing normalized real
coarsening therefore gives a continuous additive valuation into the extended real line
`WithTop ℝ`, with the same support. Strict inequalities after coarsening are characterized
by rational power tests; unequal original values may become equal after coarsening.

This is a topological prerequisite for the Berkovich-space description (B2) preceding
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
(printed p. 784). It uses Mathlib's bundled `AddValuation.map` and its actual
order topology on `WithTop ℝ`.

Adapted from @Yonoha's native proof handoff in
[Hub #3763](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3763#issuecomment-7976452115).
-/

public section

open Filter Set Topology

universe u v

namespace HigherToposTheory.NormalizedRealCoarsening

variable {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- A topologically nilpotent parameter with finite value in an additive valuation whose strict
balls are open has positive, cofinal value. No Archimedean hypothesis on the value group is
needed. -/
theorem calibrate_addValuation {R : Type v} [Ring R] [TopologicalSpace R]
    (v : AddValuation R (WithTop G)) {π : R} {u : G} (hπ : v π = ↑u)
    (hop : ∀ g : G, IsOpen {x : R | (g : WithTop G) < v x})
    (hnil : Tendsto (fun n : ℕ => π ^ n) atTop (𝓝 0)) : 0 < u ∧ Cofinal u := by
  have H (g : G) : ∃ n : ℕ, g < n • u := by
    have hmem : 0 ∈ {x : R | (g : WithTop G) < v x} := by
      change ↑g < v 0
      rw [v.map_zero]
      exact WithTop.coe_lt_top _
    obtain ⟨n, hn⟩ := (hnil.eventually ((hop g).mem_nhds hmem)).exists
    change ↑g < v (π ^ n) at hn
    rw [v.map_pow, hπ, ← WithTop.coe_nsmul] at hn
    exact ⟨n, WithTop.coe_lt_coe.mp hn⟩
  constructor
  · by_contra! h
    obtain ⟨n, hn⟩ := H 0
    exact hn.not_ge (nsmul_nonpos h n)
  · intro g
    obtain ⟨n, hn⟩ := H g
    exact ⟨n, by simpa only [natCast_zsmul] using hn.le⟩

/-- Extend a monotone additive homomorphism to extended values by fixing top, using the
existing additive and order homomorphism extensions. -/
@[expose]
def liftTop (f : G →+o ℝ) : WithTop G →+o WithTop ℝ where
  __ := f.toAddMonoidHom.withTopMap
  monotone' := (f.toOrderHom.withTopMap).monotone

omit [IsOrderedAddMonoid G] in
@[simp]
theorem liftTop_top (f : G →+o ℝ) : liftTop f ⊤ = ⊤ := rfl

omit [IsOrderedAddMonoid G] in
@[simp]
theorem liftTop_coe (f : G →+o ℝ) (g : G) : liftTop f ↑g = ↑(f g) := rfl

omit [IsOrderedAddMonoid G] in
@[simp]
theorem liftTop_eq_top_iff (f : G →+o ℝ) (z : WithTop G) :
    liftTop f z = ⊤ ↔ z = ⊤ := WithTop.map_eq_top_iff

private theorem rational_interval {t s : ℝ} (h : t < s) :
    ∃ (a : ℤ) (n : ℕ), 0 < n ∧ t * n < a ∧ (a : ℝ) < s * n := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  rw [Rat.cast_def] at hq hq'
  have hn : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  exact ⟨q.num, q.den, q.pos, (lt_div_iff₀ hn).mp hq, (div_lt_iff₀ hn).mp hq'⟩

/-- The strict cut of a normalized extended real value is detected by a raw strict comparison
of positive integer multiples with an integer multiple of the unit. In particular it does not
identify all strict comparisons of raw values with strict comparisons after coarsening. -/
theorem power_cut {u : G} (hu : 0 < u) (hc : Cofinal u) (t : ℝ) (z : WithTop G) :
    (t : WithTop ℝ) < liftTop (coarsen hu hc) z ↔
      ∃ (a : ℤ) (n : ℕ), 0 < n ∧ t * n < a ∧ ((a • u : G) : WithTop G) < n • z := by
  cases z with
  | top =>
    constructor
    · intro _
      obtain ⟨a, ha⟩ := exists_int_gt t
      exact ⟨a, 1, by decide, by simpa using ha, by simp⟩
    · intro _
      exact WithTop.coe_lt_top _
  | coe g =>
    rw [liftTop_coe, WithTop.coe_lt_coe, coarsen_apply]
    constructor
    · intro h
      obtain ⟨a, n, hn, hlo, hhi⟩ := rational_interval h
      refine ⟨a, n, hn, hlo, ?_⟩
      rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe, ← natCast_zsmul]
      apply lt_of_not_ge
      intro hk
      have hh := upper_est hu hc (n := (n : ℤ)) (by exact_mod_cast hn) hk
      push_cast at hh
      exact hhi.not_ge hh
    · rintro ⟨a, n, hn, hlo, hr⟩
      rw [← WithTop.coe_nsmul, WithTop.coe_lt_coe, ← natCast_zsmul] at hr
      have hh := lower_est hu hc (n := (n : ℤ)) (by exact_mod_cast hn) hr.le
      push_cast at hh
      exact (mul_lt_mul_iff_left₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp (hlo.trans_le hh)

variable {R : Type v} [Ring R]

/-- The actual bundled normalized additive valuation obtained by mapping the original
valuation along the normalized value-group homomorphism extended by top. -/
@[expose]
noncomputable def normalizedAddValuation (v : AddValuation R (WithTop G)) {u : G}
    (hu : 0 < u) (hc : Cofinal u) : AddValuation R (WithTop ℝ) :=
  v.map (liftTop (coarsen hu hc)) (liftTop_top _)

@[simp]
theorem normalizedAddValuation_apply (v : AddValuation R (WithTop G)) {u : G}
    (hu : 0 < u) (hc : Cofinal u) (x : R) :
    normalizedAddValuation v hu hc x = liftTop (coarsen hu hc) (v x) := rfl

/-- The support of the bundled normalized valuation is exactly that of the original valuation. -/
@[simp]
theorem normalizedAddValuation_top_iff (v : AddValuation R (WithTop G)) {u : G}
    (hu : 0 < u) (hc : Cofinal u) (x : R) :
    normalizedAddValuation v hu hc x = ⊤ ↔ v x = ⊤ := by
  rw [normalizedAddValuation_apply, liftTop_eq_top_iff]

/-- For a commutative ring this gives equality of the actual support ideals. -/
theorem normalizedAddValuation_supp {A : Type v} [CommRing A]
    (v : AddValuation A (WithTop G)) {u : G} (hu : 0 < u) (hc : Cofinal u) :
    (normalizedAddValuation v hu hc).supp = v.supp := by
  ext x
  rw [AddValuation.mem_supp_iff, AddValuation.mem_supp_iff,
    normalizedAddValuation_top_iff]

/-- The original chosen parameter with finite value equal to the unit is sent to one. -/
theorem normalizedAddValuation_parameter (v : AddValuation R (WithTop G)) {u : G}
    (hu : 0 < u) (hc : Cofinal u) {π : R} (hπ : v π = ↑u) :
    normalizedAddValuation v hu hc π = 1 := by
  rw [normalizedAddValuation_apply, hπ, liftTop_coe, coarsen_unit]
  rfl

/-- Raw weak comparisons are preserved, but equality of real values need not reflect equality
of the original values. -/
theorem normalizedAddValuation_mono_value (v : AddValuation R (WithTop G)) {u : G}
    (hu : 0 < u) (hc : Cofinal u) {a b : R} (h : v a ≤ v b) :
    normalizedAddValuation v hu hc a ≤ normalizedAddValuation v hu hc b := by
  rw [normalizedAddValuation_apply, normalizedAddValuation_apply]
  exact (liftTop (coarsen hu hc)).monotone' h

variable [TopologicalSpace R]

/-- Every real strict ball of the normalized valuation is open, by the raw power-cut
criterion and continuity of each positive power map. -/
theorem normalizedAddValuation_balls_open [ContinuousMul R]
    (v : AddValuation R (WithTop G)) {u : G} (hu : 0 < u) (hc : Cofinal u)
    (hop : ∀ g : G, IsOpen {x : R | (g : WithTop G) < v x}) (t : ℝ) :
    IsOpen {x : R | (t : WithTop ℝ) < normalizedAddValuation v hu hc x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨a, n, hn, hlo, hr⟩ := (power_cut hu hc t (v x)).mp hx
  refine ⟨(fun z : R => z ^ n) ⁻¹' {y | ((a • u : G) : WithTop G) < v y}, ?_,
    (hop (a • u)).preimage (continuous_pow n), ?_⟩
  · intro y hy
    apply (power_cut hu hc t (v y)).mpr
    exact ⟨a, n, hn, hlo, by simpa only [Set.mem_preimage, Set.mem_ofPred_eq, v.map_pow] using hy⟩
  · simpa only [Set.mem_preimage, Set.mem_ofPred_eq, v.map_pow] using hr

/-- The actual bundled normalized valuation is continuous into Mathlib's order topology on
`WithTop ℝ`, including at its support. We need only openness of the raw strict balls:
the raw valuation itself need not be continuous into the order topology on its value group. -/
theorem continuous_normalizedAddValuation [IsTopologicalRing R]
    (v : AddValuation R (WithTop G)) {u : G} (hu : 0 < u) (hc : Cofinal u)
    (hop : ∀ g : G, IsOpen {x : R | (g : WithTop G) < v x}) :
    Continuous (normalizedAddValuation v hu hc) := by
  apply OrderTopology.continuous_iff.mpr
  intro t
  constructor
  · cases t with
    | top => simp
    | coe t => exact normalizedAddValuation_balls_open v hu hc hop t
  · rw [isOpen_iff_forall_mem_open]
    intro x hx
    change normalizedAddValuation v hu hc x < t at hx
    have hfin : v x ≠ ⊤ := by
      intro h
      rw [(normalizedAddValuation_top_iff v hu hc x).2 h] at hx
      exact not_top_lt hx
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hfin
    refine ⟨(fun y : R => y - x) ⁻¹' {z | (g : WithTop G) < v z}, ?_,
      (hop g).preimage (continuous_id.sub continuous_const), ?_⟩
    · intro y hy
      change normalizedAddValuation v hu hc y < t
      change (g : WithTop G) < v (y - x) at hy
      have hv := v.map_add_eq_of_lt_left (hg ▸ hy)
      rw [add_sub_cancel] at hv
      rwa [normalizedAddValuation_apply, hv, ← normalizedAddValuation_apply]
    · change (g : WithTop G) < v (x - x)
      rw [sub_self, v.map_zero]
      exact WithTop.coe_lt_top _

end HigherToposTheory.NormalizedRealCoarsening
