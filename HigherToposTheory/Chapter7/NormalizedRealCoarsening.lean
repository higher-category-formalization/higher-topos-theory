module

public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.Synonym
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Algebra.Order.Monoid.Prod

import Mathlib.Order.Int.LeastGreatest
import Mathlib.Tactic.Linarith

/-!
# Normalized Real Coarsening of an Ordered Value Group with an Order Unit

This module constructs the canonical normalized real coarsening of an arbitrary linearly ordered
additive abelian group `G` equipped with a positive strong order unit `u` (`0 < u` and
`Cofinal u`), without assuming that `G` itself is Archimedean.

This discharges the algebraic value-group existence gate for the rank-one seminorm / Berkovich
discussion preceding **HTT Proposition 7.3.6.10** (April 9, 2017 IAS PDF,
[pp. 801–802](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=801), printed pp. 783–784;
tracked in Hub `#3761` for `#3759`). It is strictly the additive value-group construction: it does
not claim Huber-pair continuity, Berkovich point classification, sheaves, or HTT `7.3.6.10`.

## Main definitions and results

- `Cofinal u`: `∀ x : G, ∃ k : ℤ, x ≤ k • u` (equivalently, `u` is a strong order unit when
  `0 ≤ u`: `cofinal_iff_strongOrderUnit`). Every positive element of an Archimedean group is
  cofinal (`cofinal_of_archimedean`).
- `floor_bounds`: every `x : G` lies in an integer bracket `k • u ≤ x < (k + 1) • u`.
- `lower u x` and `shadow u x := sSup (lower u x)`: the real supremum of the rational lower cut
  `{ (a : ℝ) / b | 0 < b ∧ a • u ≤ b • x }`.
- `coarsen hu h : G →+o ℝ`: the normalized monotone additive homomorphism sending `u` to `1`
  (`coarsen_unit`), uniquely determined by `f u = 1` (`normalized_unique`,
  `existsUnique_normalized`) and functorial along unit-preserving monotone homomorphisms
  (`coarsen_comp`).
- `Infinitesimal u x`: `∀ n : ℤ, 0 < n → -u ≤ n • x ∧ n • x ≤ u`, characterizing the kernel of
  `coarsen` (`coarsen_eq_zero_iff`) and equality/order fibers (`coarsen_eq_iff`,
  `coarsen_pos_iff`, `coarsen_lt_iff`, `coarsen_le_iff`).
- Archimedean specialization: when `[Archimedean G]`, `Infinitesimal u x ↔ x = 0`, and `coarsen`
  is injective and strictly monotone (`coarsen_injective_of_archimedean`,
  `coarsen_strictMono_of_archimedean`).
- Non-Archimedean lexicographic witness on `ℤ ×ₗ ℤ` (`coarsen_lex`, `lex_nontrivial_kernel`,
  `not_cofinal_lex_infinitesimal`): the strictly positive generator `toLex (0, 1)` lies in the
  kernel while the order unit `lexUnit = toLex (1, 0)` maps to `1`, and `toLex (0, 1)` fails
  `Cofinal`.

## Attribution

Packages and extends the verified standalone Lean handoff posted by Keima Akasaka (`@Yonoha`) on
Hub `#3761` (`#issuecomment-7976339017`).
-/

public section

universe u v

namespace HigherToposTheory.NormalizedRealCoarsening

section General

variable {G : Type u} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- An element `u : G` is *cofinal* (a strong order unit when `0 ≤ u`) if every element of `G` is
bounded above by an integer multiple of `u`. -/
@[expose]
def Cofinal (u : G) : Prop :=
  ∀ x : G, ∃ k : ℤ, x ≤ k • u

theorem cofinal_iff_exists_nat_le {u : G} (hu : 0 ≤ u) :
    Cofinal u ↔ ∀ x : G, ∃ n : ℕ, x ≤ n • u := by
  constructor
  · intro h x
    obtain ⟨k, hk⟩ := h x
    refine ⟨k.toNat, hk.trans ?_⟩
    rw [← natCast_zsmul]
    exact zsmul_le_zsmul_left hu (Int.self_le_toNat k)
  · intro h x
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by simpa [natCast_zsmul] using hn⟩

theorem cofinal_iff_strongOrderUnit {u : G} (hu : 0 ≤ u) :
    Cofinal u ↔ ∀ x : G, ∃ n : ℕ, -(n • u) ≤ x ∧ x ≤ n • u := by
  rw [cofinal_iff_exists_nat_le hu]
  constructor
  · intro h x
    obtain ⟨a, ha⟩ := h x
    obtain ⟨b, hb⟩ := h (-x)
    refine ⟨max a b, ?_, ha.trans (nsmul_le_nsmul_left hu (le_max_left a b))⟩
    have hb' : -x ≤ max a b • u := hb.trans (nsmul_le_nsmul_left hu (le_max_right a b))
    simpa using neg_le_neg hb'
  · intro h x
    obtain ⟨n, _, hn⟩ := h x
    exact ⟨n, hn⟩

theorem cofinal_of_archimedean [Archimedean G] {u : G} (hu : 0 < u) : Cofinal u := by
  rw [cofinal_iff_exists_nat_le hu.le]
  intro x
  exact Archimedean.arch x hu

/-- Every element `x : G` lies in an integer multiple bracket `k • u ≤ x < (k + 1) • u`
relative to a positive strong order unit `u`. -/
theorem floor_bounds {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    ∃ k : ℤ, k • u ≤ x ∧ x < (k + 1) • u := by
  obtain ⟨b, hb⟩ := h x
  obtain ⟨c, hc⟩ := h (-x)
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j : ℤ => j • u ≤ x)
    ⟨b, fun _ hj => (zsmul_le_zsmul_iff_left hu).mp (hj.trans hb)⟩
    ⟨-c, by simpa using neg_le_neg hc⟩
  exact ⟨k, hk, lt_of_not_ge fun hn => (by omega : ¬ k + 1 ≤ k) (hmax _ hn)⟩

/-- The rational lower Dedekind cut of `x` relative to `u`. -/
@[expose]
def lower (u x : G) : Set ℝ :=
  {r | ∃ a b : ℤ, 0 < b ∧ a • u ≤ b • x ∧ r = (a : ℝ) / b}

/-- The normalized real shadow of `x` relative to `u`, defined as the real supremum of the rational
lower cut `lower u x`. -/
@[expose]
noncomputable def shadow (u x : G) : ℝ :=
  sSup (lower u x)

private theorem bound {u x : G} (hu : 0 < u) {k n : ℤ} (hn : 0 < n)
    (hk : n • x ≤ k • u) : ∀ r ∈ lower u x, r ≤ (k : ℝ) / n := by
  rintro _ ⟨a, b, hb, ha, rfl⟩
  have hm : (n * a) • u ≤ (b * k) • u := calc
    _ = n • (a • u) := mul_zsmul _ _ _
    _ ≤ n • (b • x) := zsmul_le_zsmul_right hn.le ha
    _ = b • (n • x) := by rw [← mul_zsmul, ← mul_zsmul, mul_comm n b]
    _ ≤ b • (k • u) := zsmul_le_zsmul_right hb.le hk
    _ = _ := (mul_zsmul _ _ _).symm
  have hh : a * n ≤ k * b := by
    simpa [mul_comm] using (zsmul_le_zsmul_iff_left hu).mp hm
  exact (div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast hn)).mpr (by exact_mod_cast hh)

private theorem lower_nonempty {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    (lower u x).Nonempty := by
  obtain ⟨k, hk, _⟩ := floor_bounds hu h x
  exact ⟨_, k, 1, by decide, by simpa using hk, rfl⟩

private theorem lower_bddAbove {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    BddAbove (lower u x) := by
  obtain ⟨k, hk⟩ := h x
  exact ⟨_, bound hu (n := 1) (by decide) (by simpa using hk)⟩

theorem lower_est {u x : G} (hu : 0 < u) (h : Cofinal u) {k n : ℤ} (hn : 0 < n)
    (hk : k • u ≤ n • x) : (k : ℝ) ≤ shadow u x * n :=
  (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp
    (le_csSup (lower_bddAbove hu h x) ⟨k, n, hn, hk, rfl⟩)

theorem upper_est {u x : G} (hu : 0 < u) (h : Cofinal u) {k n : ℤ} (hn : 0 < n)
    (hk : n • x ≤ k • u) : shadow u x * n ≤ (k : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).mp
    (csSup_le (lower_nonempty hu h x) (bound hu hn hk))

theorem shadow_mono {u : G} (hu : 0 < u) (h : Cofinal u) : Monotone (shadow u) := by
  intro x y hxy
  apply csSup_le_csSup (lower_bddAbove hu h _) (lower_nonempty hu h _)
  rintro _ ⟨a, b, hb, ha, rfl⟩
  exact ⟨a, b, hb, ha.trans (zsmul_le_zsmul_right hb.le hxy), rfl⟩

private theorem le_of_mul_le_mul_add_two {a b : ℝ}
    (h : ∀ n : ℤ, 0 < n → a * n ≤ b * n + 2) : a ≤ b := by
  by_contra! hba
  have hd : 0 < a - b := sub_pos.mpr hba
  obtain ⟨n, hn⟩ := exists_int_gt (2 / (a - b))
  have hnr : (0 : ℝ) < n := (div_pos (by norm_num : (0 : ℝ) < 2) hd).trans hn
  have h1 := (div_lt_iff₀ hd).mp hn
  have h2 := h n (by exact_mod_cast hnr)
  linarith

theorem shadow_add {u : G} (hu : 0 < u) (h : Cofinal u) (x y : G) :
    shadow u (x + y) = shadow u x + shadow u y := by
  have aux (n : ℤ) (hn : 0 < n) :
      shadow u (x + y) * n ≤ (shadow u x + shadow u y) * n + 2 ∧
      (shadow u x + shadow u y) * n ≤ shadow u (x + y) * n + 2 := by
    obtain ⟨k, hk, hk'⟩ := floor_bounds hu h (n • x)
    obtain ⟨l, hl, hl'⟩ := floor_bounds hu h (n • y)
    have hsum : (k + l) • u ≤ n • (x + y) := by
      rw [add_zsmul, zsmul_add]; exact add_le_add hk hl
    have hsum' : n • (x + y) ≤ ((k + 1) + (l + 1)) • u := by
      rw [add_zsmul, zsmul_add]; exact add_le_add hk'.le hl'.le
    have L := lower_est hu h hn hsum
    have U := upper_est hu h hn hsum'
    have LX := lower_est hu h hn hk
    have LY := lower_est hu h hn hl
    have UX := upper_est hu h hn hk'.le
    have UY := upper_est hu h hn hl'.le
    push_cast at L U UX UY
    constructor <;> linarith
  exact le_antisymm
    (le_of_mul_le_mul_add_two fun n hn => (aux n hn).1)
    (le_of_mul_le_mul_add_two fun n hn => (aux n hn).2)

theorem shadow_zero {u : G} (hu : 0 < u) (h : Cofinal u) : shadow u 0 = 0 := by
  have hz := shadow_add hu h (0 : G) 0
  simp only [add_zero] at hz
  linarith

theorem shadow_unit {u : G} (hu : 0 < u) (h : Cofinal u) : shadow u u = 1 := by
  have L := lower_est hu h (k := 1) (n := 1) (by decide) (x := u) le_rfl
  have U := upper_est hu h (k := 1) (n := 1) (by decide) (x := u) le_rfl
  simpa using le_antisymm U L

/-- The canonical normalized monotone additive homomorphism `G →+o ℝ` associated to a positive
strong order unit `u`. -/
@[expose]
noncomputable def coarsen {u : G} (hu : 0 < u) (h : Cofinal u) : G →+o ℝ where
  toFun := shadow u
  map_zero' := shadow_zero hu h
  map_add' := shadow_add hu h
  monotone' := shadow_mono hu h

@[simp]
theorem coarsen_apply {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    coarsen hu h x = shadow u x :=
  rfl

@[simp]
theorem coarsen_unit {u : G} (hu : 0 < u) (h : Cofinal u) :
    coarsen hu h u = 1 :=
  shadow_unit hu h

/-- Any monotone additive homomorphism `G →+o ℝ` sending `u` to `1` equals `coarsen hu h`. -/
theorem normalized_unique {u : G} (hu : 0 < u) (h : Cofinal u)
    (f : G →+o ℝ) (hf : f u = 1) : f = coarsen hu h := by
  ext x
  change f x = shadow u x
  have aux (n : ℤ) (hn : 0 < n) :
      f x * n ≤ shadow u x * n + 2 ∧ shadow u x * n ≤ f x * n + 2 := by
    obtain ⟨k, hk, hk'⟩ := floor_bounds hu h (n • x)
    have L := lower_est hu h hn hk
    have U := upper_est hu h hn hk'.le
    have FL := f.monotone' hk
    have FU := f.monotone' hk'.le
    change f (k • u) ≤ f (n • x) at FL
    change f (n • x) ≤ f ((k + 1) • u) at FU
    simp only [map_zsmul, hf, zsmul_eq_mul, mul_one, Int.cast_add, Int.cast_one] at FL FU
    push_cast at U
    constructor <;> linarith
  exact le_antisymm
    (le_of_mul_le_mul_add_two fun n hn => (aux n hn).1)
    (le_of_mul_le_mul_add_two fun n hn => (aux n hn).2)

/-- Existence and uniqueness of the normalized monotone additive homomorphism `G →+o ℝ` sending a
positive strong order unit `u` to `1`. -/
theorem existsUnique_normalized {u : G} (hu : 0 < u) (h : Cofinal u) :
    ∃! f : G →+o ℝ, f u = 1 :=
  ⟨coarsen hu h, coarsen_unit hu h, normalized_unique hu h⟩

/-- Functoriality of normalized real coarsening along a unit-preserving monotone additive
homomorphism. -/
theorem coarsen_comp {H : Type v} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (φ : H →+o G) {v : H} {u : G} (hv : 0 < v) (hvc : Cofinal v)
    (hu : 0 < u) (huc : Cofinal u) (hφ : φ v = u) :
    (coarsen hu huc).comp φ = coarsen hv hvc :=
  normalized_unique hv hvc ((coarsen hu huc).comp φ) (by
    change coarsen hu huc (φ v) = 1
    rw [hφ, coarsen_unit])

/-- Raw infinitesimals relative to `u`, before passing to any Archimedean quotient. -/
@[expose]
def Infinitesimal (u x : G) : Prop :=
  ∀ n : ℤ, 0 < n → -u ≤ n • x ∧ n • x ≤ u

theorem infinitesimal_iff_forall_int {u x : G} (hu : 0 ≤ u) :
    Infinitesimal u x ↔ ∀ n : ℤ, -u ≤ n • x ∧ n • x ≤ u := by
  constructor
  · intro hx n
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · obtain ⟨hl, hr⟩ := hx (-n) (neg_pos.mpr hn)
      rw [neg_zsmul] at hl hr
      exact ⟨by simpa using neg_le_neg hr, by simpa using neg_le_neg hl⟩
    · exact ⟨by simpa using neg_nonpos.mpr hu, by simpa using hu⟩
    · exact hx n hn
  · intro hx n _
    exact hx n

theorem infinitesimal_iff_forall_nat {u x : G} (hu : 0 ≤ u) :
    Infinitesimal u x ↔ ∀ n : ℕ, -u ≤ (n : ℤ) • x ∧ (n : ℤ) • x ≤ u := by
  constructor
  · intro hx n
    exact (infinitesimal_iff_forall_int hu).mp hx n
  · intro hx n hn
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn.le
    exact hx m

/-- The kernel of `coarsen hu h` consists precisely of the infinitesimals relative to `u`. -/
theorem coarsen_eq_zero_iff {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    coarsen hu h x = 0 ↔ Infinitesimal u x := by
  change shadow u x = 0 ↔ _
  constructor
  · intro hz n hn
    obtain ⟨k, hk, hk'⟩ := floor_bounds hu h (n • x)
    have L := lower_est hu h hn hk
    have U := upper_est hu h hn hk'.le
    rw [hz, zero_mul] at L U
    have h0 : k ≤ 0 := by exact_mod_cast L
    have h1 : 0 ≤ k + 1 := by exact_mod_cast U
    constructor
    · have hle := (zsmul_le_zsmul_iff_left hu).mpr (by omega : -1 ≤ k)
      exact (by simpa using hle : -u ≤ k • u).trans hk
    · have hle := (zsmul_le_zsmul_iff_left hu).mpr (by omega : k + 1 ≤ 1)
      exact hk'.le.trans (by simpa using hle)
  · intro hx
    have aux (n : ℤ) (hn : 0 < n) : (-1 : ℝ) ≤ shadow u x * n ∧ shadow u x * n ≤ 1 := by
      obtain ⟨hl, hr⟩ := hx n hn
      have L := lower_est hu h (k := -1) hn (by simpa using hl)
      have U := upper_est hu h (k := 1) hn (by simpa using hr)
      exact ⟨by simpa using L, by simpa using U⟩
    apply le_antisymm
    · apply le_of_mul_le_mul_add_two; intro n hn; linarith [(aux n hn).2]
    · apply le_of_mul_le_mul_add_two; intro n hn; linarith [(aux n hn).1]

theorem coarsen_eq_iff {u : G} (hu : 0 < u) (h : Cofinal u) (x y : G) :
    coarsen hu h x = coarsen hu h y ↔ Infinitesimal u (x - y) := by
  rw [← sub_eq_zero, ← map_sub, coarsen_eq_zero_iff]

theorem coarsen_pos_iff {u : G} (hu : 0 < u) (h : Cofinal u) (x : G) :
    0 < coarsen hu h x ↔ ∃ n : ℤ, 0 < n ∧ u ≤ n • x := by
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := exists_int_gt (1 / coarsen hu h x)
    have hnr : (0 : ℝ) < n := (div_pos zero_lt_one hx).trans hn
    have hnz : (0 : ℤ) < n := by exact_mod_cast hnr
    refine ⟨n, hnz, ?_⟩
    by_contra! hlt
    have hU := upper_est hu h (k := 1) hnz (by simpa using hlt.le)
    have h1 := (div_lt_iff₀ hx).mp hn
    have hU' : coarsen hu h x * n ≤ 1 := by simpa using hU
    linarith
  · rintro ⟨n, hn, hux⟩
    have hL := lower_est hu h (k := 1) hn (by simpa using hux)
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hL' : (1 : ℝ) ≤ coarsen hu h x * n := by simpa using hL
    have : 0 < coarsen hu h x * n := lt_of_lt_of_le zero_lt_one hL'
    exact pos_of_mul_pos_left this hnr.le

theorem coarsen_lt_iff {u : G} (hu : 0 < u) (h : Cofinal u) (x y : G) :
    coarsen hu h x < coarsen hu h y ↔ ∃ n : ℤ, 0 < n ∧ u ≤ n • (y - x) := by
  rw [← sub_pos, ← map_sub, coarsen_pos_iff]

theorem coarsen_le_iff {u : G} (hu : 0 < u) (h : Cofinal u) (x y : G) :
    coarsen hu h x ≤ coarsen hu h y ↔ ∀ n : ℤ, 0 < n → n • (x - y) ≤ u := by
  constructor
  · intro hle n hn
    by_contra! hlt
    have : coarsen hu h y < coarsen hu h x :=
      (coarsen_lt_iff hu h y x).mpr ⟨n, hn, hlt.le⟩
    exact not_lt_of_ge hle this
  · intro hbound
    by_contra! hlt
    obtain ⟨n, hn, hux⟩ := (coarsen_lt_iff hu h y x).mp hlt
    have h2 : (2 * n) • (x - y) ≤ u := hbound (2 * n) (by omega)
    have h2u : (2 : ℤ) • u ≤ u := calc
      (2 : ℤ) • u ≤ (2 : ℤ) • (n • (x - y)) := zsmul_le_zsmul_right (by decide) hux
      _ = (2 * n) • (x - y) := (mul_zsmul _ _ _).symm
      _ ≤ u := h2
    have h2u' : u + u ≤ u := by simpa [two_zsmul] using h2u
    have : u ≤ 0 := by
      have := add_le_add_right h2u' (-u)
      simpa using this
    exact not_lt_of_ge this hu

section Archimedean

variable [Archimedean G]

theorem infinitesimal_iff_eq_zero_of_archimedean {u : G} (hu : 0 < u) (x : G) :
    Infinitesimal u x ↔ x = 0 := by
  constructor
  · intro hx
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · obtain ⟨n, hn⟩ := Archimedean.arch u (neg_pos.mpr hlt)
      have hpos : (0 : ℤ) < (n + 1 : ℕ) := by omega
      have hbound := (hx (n + 1 : ℕ) hpos).1
      have hstep : u < (n + 1) • (-x) := by
        rw [succ_nsmul]
        exact lt_of_le_of_lt hn (lt_add_of_pos_right _ (neg_pos.mpr hlt))
      have hneg : ((n + 1 : ℕ) : ℤ) • x < -u := by
        rw [natCast_zsmul]
        have := neg_lt_neg hstep
        simpa [nsmul_neg] using this
      exact absurd hbound (not_le_of_gt hneg)
    · rfl
    · obtain ⟨n, hn⟩ := Archimedean.arch u hgt
      have hpos : (0 : ℤ) < (n + 1 : ℕ) := by omega
      have hbound := (hx (n + 1 : ℕ) hpos).2
      have hstep : u < (n + 1) • x := by
        rw [succ_nsmul]
        exact lt_of_le_of_lt hn (lt_add_of_pos_right _ hgt)
      rw [natCast_zsmul] at hbound
      exact absurd hbound (not_le_of_gt hstep)
  · rintro rfl n _
    exact ⟨by simpa using neg_nonpos.mpr hu.le, by simpa using hu.le⟩

theorem coarsen_injective_of_archimedean {u : G} (hu : 0 < u) :
    Function.Injective (coarsen hu (cofinal_of_archimedean hu)) := by
  intro x y hxy
  rw [coarsen_eq_iff, infinitesimal_iff_eq_zero_of_archimedean hu, sub_eq_zero] at hxy
  exact hxy

theorem coarsen_strictMono_of_archimedean {u : G} (hu : 0 < u) :
    StrictMono (coarsen hu (cofinal_of_archimedean hu)) :=
  (shadow_mono hu (cofinal_of_archimedean hu)).strictMono_of_injective
    (coarsen_injective_of_archimedean hu)

end Archimedean

end General

section LexWitness

/-- The positive strong order unit `(1, 0)` in the non-Archimedean lexicographic group `ℤ ×ₗ ℤ`. -/
@[expose]
def lexUnit : ℤ ×ₗ ℤ :=
  toLex (1, 0)

theorem lexUnit_pos : 0 < lexUnit :=
  Prod.Lex.lt_iff.mpr (Or.inl (by decide))

theorem lexUnit_cofinal : Cofinal lexUnit := by
  intro x
  refine ⟨(ofLex x).1 + 1, Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
  change (ofLex x).1 < ((ofLex x).1 + 1) • (1 : ℤ)
  simp

/-- On `ℤ ×ₗ ℤ`, normalized coarsening at `lexUnit = toLex (1, 0)` is the first projection. -/
theorem coarsen_lex (a b : ℤ) :
    coarsen lexUnit_pos lexUnit_cofinal (toLex (a, b)) = (a : ℝ) := by
  let proj : (ℤ ×ₗ ℤ) →+o ℝ :=
    { toFun := fun x => ((ofLex x).1 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by
        simp only [ofLex_add, Prod.fst_add, Int.cast_add]
      monotone' := fun x y hxy => by
        dsimp only
        rw [Prod.Lex.le_iff] at hxy
        rcases hxy with hlt | ⟨heq, _⟩
        · exact_mod_cast hlt.le
        · rw [heq] }
  have hproj : proj = coarsen lexUnit_pos lexUnit_cofinal :=
    normalized_unique lexUnit_pos lexUnit_cofinal proj (by
      show ((ofLex lexUnit).1 : ℝ) = 1
      simp [lexUnit])
  exact (congrArg (fun f => f (toLex (a, b))) hproj).symm

/-- Non-Archimedean lexicographic regression: in `ℤ ×ₗ ℤ`, the strictly positive generator
`toLex (0, 1)` lies in the kernel of `coarsen`, while `lexUnit = toLex (1, 0)` maps to `1`. -/
theorem lex_nontrivial_kernel :
    let e : ℤ ×ₗ ℤ := toLex (0, 1)
    0 < e ∧ coarsen lexUnit_pos lexUnit_cofinal e = 0 ∧
      coarsen lexUnit_pos lexUnit_cofinal lexUnit = 1 := by
  dsimp only
  refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩), ?_, coarsen_unit lexUnit_pos lexUnit_cofinal⟩
  apply (coarsen_eq_zero_iff lexUnit_pos lexUnit_cofinal _).mpr
  intro n _
  constructor
  · apply Prod.Lex.le_iff.mpr
    left
    change -(1 : ℤ) < n • (0 : ℤ)
    simp
  · apply Prod.Lex.le_iff.mpr
    left
    change n • (0 : ℤ) < (1 : ℤ)
    simp

/-- Negative control: `toLex (0, 1)` is strictly positive in `ℤ ×ₗ ℤ`, yet fails `Cofinal`,
showing that the strong order unit hypothesis is non-redundant. -/
theorem not_cofinal_lex_infinitesimal : ¬ Cofinal (toLex (0, 1) : ℤ ×ₗ ℤ) := by
  intro hc
  obtain ⟨k, hk⟩ := hc lexUnit
  rw [Prod.Lex.le_iff] at hk
  rcases hk with hlt | ⟨heq, _⟩
  · change (1 : ℤ) < k • (0 : ℤ) at hlt
    simp at hlt
  · change (1 : ℤ) = k • (0 : ℤ) at heq
    simp at heq

end LexWitness

end HigherToposTheory.NormalizedRealCoarsening
