module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Nilpotent.Defs
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Category.TopCat.Limits.Basic

import HigherToposTheory.Chapter7.InductiveAndInverseLimitDim
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Normed.Unbundled.IsPowMulUnique
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact

/-!
# Bounded Multiplicative Seminorms and Analytic Spectrum Prerequisites (HTT 7.3.6.10)

Reusable topological and analytic ingredients for the Berkovich description `(B2)` preceding
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
(April 9, 2017 IAS PDF pp. 801–802, printed pp. 783–784; cf. also Achinger,
*Introduction to Non-Archimedean Geometry*, §12.5.1, Def. 12.5.12, p. 105):

1. **Compact Hausdorff space of bounded multiplicative seminorms (`Points`)**:
   For a ring `A` equipped with a nonnegative submultiplicative real control `N : Control A`
   and a base ring map `ι : K →+* A` with target values `v : K → ℝ`, the power trick proves that
   boundedness by an arbitrary constant `∃ C ≥ 0, ∀ a, p a ≤ C * N.value a` is equivalent to
   pointwise domination `∀ a, p a ≤ N.value a` (`bounded_iff_dominated`). Since the normalized
   multiplicative ultrametric seminorm laws `Laws ι v p` form a closed subset of `A → ℝ` in the
   pointwise topology (`laws_closed`), the space `Points ι v N` is compact Hausdorff
   (`locus_compact`, `compact_t2`), without assuming Banach completeness or a chosen compact model.
2. **Contravariant functoriality (`pull`)**:
   Bounded `K`-compatible ring homomorphisms `f : A →+* B` induce continuous pullback maps
   `pull f fac hf : C(Points jb absK M, Points ι absK N)` obeying strict identity and composition
   laws (`pull_id`, `pull_comp`).
3. **Rank-one point realization (`nnHom`, `continuous_iff_bounded`, `locus_eq_realPoint`)**:
   Every bounded point is Lipschitz (hence continuous) for a pseudometric `dist a b = N.value (a - b)`,
   satisfies `p a ≤ 1` on power-bounded elements (`powerBounded_le_one`), and yields a continuous
   ultrametric `MonoidWithZeroHom` `nnHom l : A →*₀ ℝ≥0`. Conversely, with `N.value 1 ≤ 1` and a
   calibrated unit `e : Aˣ` with `1 < p e`, continuity at `0` implies domination by `N`.
4. **Residue support and dimension-zero spectra (`ResidueSupport`)**:
   Purely algebraic faithful descent along any surjective ring map whose kernel equals the zero locus
   (`existsUnique_faithful_descent`), finiteness/discreteness/covering-dimension `≤ 0` for split
   rings with joint nilpotent kernel (`finite_discrete_of_joint_nilpotence`,
   `hasCoveringDimLE_zero_of_joint_nilpotence`), and the general nonsplit Artinian theorem for
   finite-dimensional commutative algebras over complete nontrivially normed fields via
   `MulAlgebraNorm.unique` (`supportPrime_injective_of_finiteDimensional`,
   `finite_discrete_of_finiteDimensional`, `hasCoveringDimLE_zero_of_finiteDimensional`).
5. **Cofiltered `TopCat` limit of clipped finite-evaluation images and compact threshold charts
   (`FiniteImage`, `clippedIsLimit`, `ThresholdCharts`)**:
   Any compact space with a separating family of continuous real functions is the cofiltered
   `TopCat` limit of its finite evaluation images (`FiniteImage.isLimit`). Applied to clipped
   coordinates `max (c ^ m) (p a)` for `c < 1`, this exhibits `Points ι vK N` as a cofiltered
   `TopCat` limit (`clippedIsLimit`), yielding a covering-dimension bound from finite clipped stages
   (`hasCoveringDimLE_of_clippedStages`) and a finite closed compact chart decomposition
   (`ThresholdCharts.clipped_range`, `ThresholdCharts.hasCoveringDimLE_clipped_range`).
6. **Product-ring spectrum (`product_homeo`)**:
   For `K × K` with diagonal structure map and `max` control, `ProductPoints l` is homeomorphic to
   the discrete two-point space `Bool`.

This module supplies standalone topological and analytic prerequisites only; it makes no claim on
affinoid Tate-algebra theory, the Zariski–Riemann comparison, sheaves, or HTT Proposition 7.3.6.10.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite Set Topology
open scoped NNReal

namespace HigherToposTheory

namespace BoundedSpectrum

universe u v w w'

section Core

variable {K : Type u} {A : Type v} [Ring K] [Ring A]

/-- A real control on a ring `A`: a nonnegative submultiplicative function `A → ℝ`.
No Banach completeness, nonvanishing, or `value 1 = 1` assumption is required. -/
structure Control (A : Type v) [Ring A] where
  value : A → ℝ
  nonneg : ∀ a, 0 ≤ value a
  mul_le : ∀ a b, value (a * b) ≤ value a * value b

theorem Control.pow_le (N : Control A) (a : A) {n : ℕ} (hn : 0 < n) :
    N.value (a ^ n) ≤ N.value a ^ n := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      simp
    · rw [pow_succ, pow_succ]
      exact (N.mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (ih (Nat.pos_of_ne_zero z)) (N.nonneg _))

theorem Control.pow_le_all (N : Control A) (h₁ : N.value 1 ≤ 1) (a : A) (n : ℕ) :
    N.value (a ^ n) ≤ N.value a ^ n := by
  cases n with
  | zero => simpa using h₁
  | succ n => exact N.pow_le _ (Nat.succ_pos _)

/-- Normalized multiplicative nonarchimedean seminorm laws for `p : A → ℝ` extending `absK : K → ℝ`
along a ring homomorphism `ι : K →+* A`. -/
structure Laws (ι : K →+* A) (absK : K → ℝ) (p : A → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ p a
  zero : p 0 = 0
  one : p 1 = 1
  mul : ∀ a b, p (a * b) = p a * p b
  neg : ∀ a, p (-a) = p a
  ultra : ∀ a b, p (a + b) ≤ max (p a) (p b)
  extBase : ∀ c, p (ι c) = absK c

/-- Smart constructor deriving `p (-a) = p a` automatically from `nonneg`, `one`, and `mul`. -/
theorem Laws.mk_of_mul_one {ι : K →+* A} {absK : K → ℝ} {p : A → ℝ}
    (nonneg : ∀ a, 0 ≤ p a) (zero : p 0 = 0) (one : p 1 = 1)
    (mul : ∀ a b, p (a * b) = p a * p b)
    (ultra : ∀ a b, p (a + b) ≤ max (p a) (p b))
    (extBase : ∀ c, p (ι c) = absK c) : Laws ι absK p := by
  have hneg1 : p (-1) = 1 := by
    have hsq : p (-1) * p (-1) = 1 := by
      rw [← mul, neg_mul_neg, one_mul, one]
    have hsq' : (p (-1) - 1) * (p (-1) + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hsq' with h | h
    · linarith
    · linarith [nonneg (-1)]
  refine ⟨nonneg, zero, one, mul, ?_, ultra, extBase⟩
  intro a
  rw [← neg_one_mul, mul, hneg1, one_mul]

variable {ι : K →+* A} {absK : K → ℝ} {p : A → ℝ}

theorem Laws.pow (l : Laws ι absK p) (a : A) (n : ℕ) : p (a ^ n) = p a ^ n := by
  induction n with
  | zero => simpa using l.one
  | succ n ih => rw [pow_succ, pow_succ, l.mul, ih]

/-- A real function `p : A → ℝ` is bounded relative to a control `N` if `p ≤ C * N.value` for some
nonnegative constant `C`. -/
@[expose]
def Bounded (p : A → ℝ) (N : Control A) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, p a ≤ C * N.value a

/-- Power-trick reduction: for a normalized multiplicative seminorm, boundedness by an arbitrary
constant is equivalent to pointwise domination `p a ≤ N.value a`. -/
theorem bounded_iff_dominated (l : Laws ι absK p) (N : Control A) :
    Bounded p N ↔ ∀ a, p a ≤ N.value a := by
  constructor
  · rintro ⟨C, hC, h⟩ a
    by_cases z : N.value a = 0
    · simpa [z] using h a
    have pos := lt_of_le_of_ne (N.nonneg a) (Ne.symm z)
    by_contra! hlt
    have hr : 1 < p a / N.value a := (one_lt_div pos).2 hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max C 1) hr
    have nz : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hn
      exact (not_lt_of_ge (le_max_right C 1)) hn
    have lhs : p a ^ n ≤ C * N.value a ^ n :=
      (l.pow a n ▸ h (a ^ n)).trans
        (mul_le_mul_of_nonneg_left (N.pow_le a (Nat.pos_of_ne_zero nz)) hC)
    rw [div_pow] at hn
    exact (not_lt_of_ge ((div_le_iff₀ (pow_pos pos n)).2 lhs))
      (lt_of_le_of_lt (le_max_left C 1) hn)
  · intro h
    exact ⟨1, zero_le_one, fun a => by simpa using h a⟩

private theorem closed_all {T : Type*} [TopologicalSpace T] {B : Type*} {P : B → T → Prop}
    (cl : ∀ b, IsClosed {t | P b t}) : IsClosed {t : T | ∀ b, P b t} := by
  have eq : {t : T | ∀ b, P b t} = ⋂ b, {t | P b t} := by ext t; simp
  rw [eq]
  exact isClosed_iInter cl

/-- The seminorm axioms `Laws ι v` cut out a closed subset of `A → ℝ` in the pointwise topology. -/
theorem laws_closed (ι : K →+* A) (v : K → ℝ) : IsClosed {p : A → ℝ | Laws ι v p} := by
  have V (a : A) : Continuous (fun p : A → ℝ => p a) := continuous_apply a
  have e : {p : A → ℝ | Laws ι v p} =
      {p | ∀ a, 0 ≤ p a} ∩ ({p | p 0 = 0} ∩ ({p | p 1 = 1} ∩
      ({p | ∀ a b, p (a * b) = p a * p b} ∩ ({p | ∀ a, p (-a) = p a} ∩
      ({p | ∀ a b, p (a + b) ≤ max (p a) (p b)} ∩ {p | ∀ c, p (ι c) = v c}))))) := by
    ext p
    constructor
    · intro h
      exact ⟨h.nonneg, h.zero, h.one, h.mul, h.neg, h.ultra, h.extBase⟩
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  rw [e]
  refine (closed_all fun a => isClosed_le continuous_const (V a)).inter ?_
  refine (isClosed_eq (V 0) continuous_const).inter ?_
  refine (isClosed_eq (V 1) continuous_const).inter ?_
  refine (closed_all fun a => closed_all fun b => isClosed_eq (V (a * b)) ((V a).mul (V b))).inter ?_
  refine (closed_all fun a => isClosed_eq (V (-a)) (V a)).inter ?_
  exact (closed_all fun a => closed_all fun b => isClosed_le (V (a + b)) ((V a).max (V b))).inter
    (closed_all fun c => isClosed_eq (V (ι c)) continuous_const)

/-- The set of bounded normalized multiplicative nonarchimedean seminorms on `A` extending `v` along
`ι`, as a subset of `A → ℝ`. -/
@[expose]
def locus (ι : K →+* A) (v : K → ℝ) (N : Control A) : Set (A → ℝ) :=
  {p | Laws ι v p ∧ Bounded p N}

theorem locus_eq (ι : K →+* A) (v : K → ℝ) (N : Control A) :
    locus ι v N = {p | Laws ι v p} ∩ univ.pi (fun a => Icc 0 (N.value a)) := by
  ext p
  constructor
  · rintro ⟨l, h⟩
    exact ⟨l, mem_univ_pi.mpr fun a => ⟨l.nonneg a, (bounded_iff_dominated l N).1 h a⟩⟩
  · rintro ⟨l, h⟩
    exact ⟨l, (bounded_iff_dominated l N).2 fun a => (mem_univ_pi.mp h a).2⟩

/-- Tychonoff compactness of `locus ι v N` in the pointwise topology on `A → ℝ`. -/
theorem locus_compact (ι : K →+* A) (v : K → ℝ) (N : Control A) : IsCompact (locus ι v N) := by
  rw [locus_eq, Set.inter_comm]
  exact (isCompact_univ_pi fun a => (isCompact_Icc : IsCompact (Icc 0 (N.value a)))).inter_right
    (laws_closed ι v)

/-- The topological space of bounded normalized multiplicative nonarchimedean seminorms on `A`
extending `v` along `ι`, endowed with the subspace topology of pointwise convergence in `A → ℝ`. -/
abbrev Points (ι : K →+* A) (v : K → ℝ) (N : Control A) := ↥(locus ι v N)

instance instCompactSpacePoints (ι : K →+* A) (v : K → ℝ) (N : Control A) :
    CompactSpace (Points ι v N) :=
  isCompact_iff_compactSpace.mp (locus_compact ι v N)

theorem compact_t2 (ι : K →+* A) (v : K → ℝ) (N : Control A) :
    CompactSpace (Points ι v N) ∧ T2Space (Points ι v N) :=
  ⟨instCompactSpacePoints ι v N, inferInstance⟩

end Core

section Functoriality

variable {K : Type u} {A : Type v} {B : Type w} {D : Type w'}
  [Ring K] [Ring A] [Ring B] [Ring D]
  {ι : K →+* A} {jb : K →+* B} {jd : K →+* D} {absK : K → ℝ}
  {N : Control A} {M : Control B} {H : Control D}

/-- A ring homomorphism `f : A →+* B` is bounded from control `N` to control `M` if
`M.value (f a) ≤ C * N.value a` for some constant `C ≥ 0`. -/
@[expose]
def BoundedMap (N : Control A) (M : Control B) (f : A →+* B) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a, M.value (f a) ≤ C * N.value a

theorem Laws.comp (f : A →+* B) (fac : f.comp ι = jb)
    {q : B → ℝ} (l : Laws jb absK q) : Laws ι absK (q ∘ f) := by
  refine ⟨fun a => l.nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [l.zero]
  · simp [l.one]
  · intro a b; simp [l.mul]
  · intro a; simp [l.neg]
  · intro a b; simpa [Function.comp_def] using l.ultra (f a) (f b)
  · intro a; change q ((f.comp ι) a) = _; rw [fac, l.extBase]

/-- Contravariant continuous pullback of bounded multiplicative seminorms along a bounded
`K`-compatible ring homomorphism. -/
@[expose]
def pull (f : A →+* B) (fac : f.comp ι = jb) (hf : BoundedMap N M f) :
    C(Points jb absK M, Points ι absK N) where
  toFun q := ⟨q.val ∘ f, q.property.1.comp f fac, by
    obtain ⟨C, hC, ctl⟩ := hf
    exact ⟨C, hC, fun a =>
      ((bounded_iff_dominated q.property.1 M).mp q.property.2 (f a)).trans (ctl a)⟩⟩
  continuous_toFun := by
    have hc : Continuous (fun q : Points jb absK M => fun a : A => q.val (f a)) :=
      continuous_pi fun a => (continuous_apply (f a)).comp continuous_subtype_val
    exact hc.subtype_mk _

@[simp]
theorem pull_apply (f : A →+* B) (fac : f.comp ι = jb) (hf : BoundedMap N M f)
    (q : Points jb absK M) (a : A) : (pull f fac hf q).val a = q.val (f a) := rfl

theorem boundedMap_id (N : Control A) : BoundedMap N N (RingHom.id A) :=
  ⟨1, zero_le_one, fun a => by simp⟩

theorem BoundedMap.comp {f : A →+* B} {g : B →+* D}
    (hf : BoundedMap N M f) (hg : BoundedMap M H g) : BoundedMap N H (g.comp f) := by
  obtain ⟨c, hc, lf⟩ := hf
  obtain ⟨b, hb, lg⟩ := hg
  refine ⟨b * c, mul_nonneg hb hc, fun a => ?_⟩
  rw [RingHom.comp_apply, mul_assoc]
  exact (lg _).trans (mul_le_mul_of_nonneg_left (lf _) hb)

theorem pull_id (q : Points ι absK N) :
    pull (RingHom.id A) (RingHom.id_comp ι) (boundedMap_id N) q = q := rfl

theorem pull_id_eq :
    pull (ι := ι) (absK := absK) (RingHom.id A) (RingHom.id_comp ι) (boundedMap_id N) =
      ContinuousMap.id _ := rfl

theorem pull_comp {f : A →+* B} {g : B →+* D}
    (ff : f.comp ι = jb) (fg : g.comp jb = jd)
    (hf : BoundedMap N M f) (hg : BoundedMap M H g) (q : Points jd absK H) :
    pull (g.comp f) (by rw [RingHom.comp_assoc, ff, fg]) (hf.comp hg) q =
      pull f ff hf (pull g fg hg q) := rfl

theorem pull_comp_eq {f : A →+* B} {g : B →+* D}
    (ff : f.comp ι = jb) (fg : g.comp jb = jd)
    (hf : BoundedMap N M f) (hg : BoundedMap M H g) :
    pull (absK := absK) (g.comp f) (by rw [RingHom.comp_assoc, ff, fg]) (hf.comp hg) =
      (pull f ff hf).comp (pull g fg hg) := rfl

end Functoriality

section RankOneRealization

/-- Integer grids in ordinary powers separate any two distinct nonnegative real values.
The two nonnegative exponents `j, m` represent a possibly negative ratio exponent, so no inverses
in the source ring are required. -/
theorem power_cut {x y c : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hc : 1 < c) :
    ∃ n j m : ℕ, 0 < n ∧ x ^ n * c ^ j < c ^ m ∧ c ^ m < y ^ n * c ^ j := by
  have hcp := zero_lt_one.trans hc
  obtain hzero | hpos := hx.eq_or_lt
  · subst x
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / y) hc
    have lo := (div_lt_iff₀ hxy).mp hj
    exact ⟨1, j, 0, Nat.zero_lt_succ _, by simp, by simpa [mul_comm] using lo⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c ((one_lt_div hpos).mpr hxy)
  have hnp : n ≠ 0 := by rintro rfl; simp at hn; exact (not_lt_of_ge hc.le) hn
  rw [div_pow] at hn
  have big := (lt_div_iff₀ (pow_pos hpos n)).mp hn
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (1 / x ^ n) hc
  have scal : 1 < x ^ n * c ^ j := by
    simpa [mul_comm] using (div_lt_iff₀ (pow_pos hpos n)).mp hj
  obtain ⟨k, l, u⟩ := exists_nat_pow_near scal.le hc
  refine ⟨n, j, k + 1, Nat.pos_of_ne_zero hnp, u, ?_⟩
  rw [pow_succ]
  calc
    c ^ k * c ≤ (x ^ n * c ^ j) * c := mul_le_mul_of_nonneg_right l hcp.le
    _ = (c * x ^ n) * c ^ j := by ac_rfl
    _ < y ^ n * c ^ j := mul_lt_mul_of_pos_right big (pow_pos hcp j)

variable {K : Type u} {A : Type v} [Ring K] [Ring A]
  {ι : K →+* A} {v : K → ℝ} {p : A → ℝ} (l : Laws ι v p) (N : Control A)

include l in
theorem sub_dist (a b : A) : |p a - p b| ≤ p (a - b) := by
  have oneSided (x y : A) : p x - p y ≤ p (x - y) := by
    have h : p x ≤ max (p (x - y)) (p y) := by
      simpa only [sub_add_cancel] using l.ultra (x - y) y
    rcases le_max_iff.mp h with h | h
    · exact (sub_le_self _ (l.nonneg _)).trans h
    · exact (sub_nonpos.mpr h).trans (l.nonneg _)
  exact abs_sub_le_iff.mpr
    ⟨oneSided a b, by simpa only [← neg_sub a b, l.neg] using oneSided b a⟩

include l in
/-- Any power-bounded element of `A` has value `≤ 1` under every bounded seminorm `p`. -/
theorem powerBounded_le_one (hp : Bounded p N) {a : A}
    (h : BddAbove (Set.range fun n : ℕ => N.value (a ^ n))) : p a ≤ 1 := by
  obtain ⟨c, hc⟩ := h
  by_contra! hgt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c hgt
  have b := ((bounded_iff_dominated l N).mp hp (a ^ n)).trans (hc (Set.mem_range_self n))
  rw [l.pow] at b
  exact hn.not_ge b

section Continuity

variable [PseudoMetricSpace A] (distN : ∀ a b : A, dist a b = N.value (a - b))

include l distN in
theorem continuous_of_bounded (hp : Bounded p N) : Continuous p := by
  apply Metric.continuous_iff.mpr
  intro b ε hε
  refine ⟨ε, hε, fun a ha => ?_⟩
  rw [distN] at ha
  rw [Real.dist_eq]
  exact ((sub_dist l a b).trans ((bounded_iff_dominated l N).mp hp (a - b))).trans_lt ha

include l distN in
theorem small_of_continuousAt (cont : ContinuousAt p 0) (a : A) (small : N.value a < 1) :
    p a < 1 := by
  obtain ⟨δ, hδ, ball⟩ := Metric.continuousAt_iff.mp cont 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) small
  have hnpos : n ≠ 0 := by
    rintro rfl; rw [pow_zero] at hn; exact (hn.trans_le (min_le_right _ _)).false
  have H : dist (a ^ n) 0 < δ := by
    rw [distN, sub_zero]
    exact (N.pow_le a (Nat.pos_of_ne_zero hnpos)).trans_lt (hn.trans_le (min_le_left _ _))
  have B := ball H
  rw [Real.dist_eq, l.zero, sub_zero, abs_of_nonneg (l.nonneg _), l.pow] at B
  by_contra! h
  exact B.not_ge (one_le_pow₀ h)

include l distN in
theorem dominated_of_continuousAt (h₁ : N.value 1 ≤ 1) (e : Aˣ)
    (hc : 1 < p e) (he : N.value ↑e ≤ p e) (hi : N.value ↑(e⁻¹) ≤ (p e)⁻¹)
    (cont : ContinuousAt p 0) (a : A) : p a ≤ N.value a := by
  by_contra! bad
  obtain ⟨n, j, m, hn, lo, up⟩ := power_cut (N.nonneg a) bad hc
  let t : A := (a ^ n * (e : A) ^ j) * ((e⁻¹ : Aˣ) : A) ^ m
  have pos : 0 < p ↑e ^ m := pow_pos (zero_lt_one.trans hc) m
  have invp : p (↑(e⁻¹) : A) = (p ↑e)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← l.mul]; simpa using l.one)
  have hM : N.value ((e : A) ^ j) ≤ p e ^ j :=
    (N.pow_le_all h₁ _ _).trans (pow_le_pow_left₀ (N.nonneg _) he _)
  have hI : N.value (((e⁻¹ : Aˣ) : A) ^ m) ≤ (p e)⁻¹ ^ m :=
    (N.pow_le_all h₁ _ _).trans (pow_le_pow_left₀ (N.nonneg _) hi _)
  have small : N.value t < 1 := by
    have hA := (N.mul_le (a ^ n) ((e : A) ^ j)).trans
      (mul_le_mul (N.pow_le a hn) hM (N.nonneg _) (pow_nonneg (N.nonneg _) _))
    have hB := (N.mul_le _ _).trans (mul_le_mul hA hI (N.nonneg _)
      (mul_nonneg (pow_nonneg (N.nonneg _) _) (pow_nonneg (l.nonneg _) _)))
    exact hB.trans_lt (by rw [inv_pow, ← div_eq_mul_inv]; exact (div_lt_one pos).mpr lo)
  have big : 1 < p t := by
    dsimp [t]
    rw [l.mul, l.mul, l.pow, l.pow, l.pow, invp, inv_pow, ← div_eq_mul_inv]
    exact (one_lt_div pos).mpr up
  exact big.not_ge (small_of_continuousAt l N distN cont t small).le

include l distN in
theorem continuous_iff_bounded (h₁ : N.value 1 ≤ 1) (e : Aˣ)
    (hc : 1 < p e) (he : N.value ↑e ≤ p e) (hi : N.value ↑(e⁻¹) ≤ (p e)⁻¹) :
    Continuous p ↔ Bounded p N :=
  ⟨fun h => (bounded_iff_dominated l N).mpr
     (dominated_of_continuousAt l N distN h₁ e hc he hi h.continuousAt),
    continuous_of_bounded l N distN⟩

/-- Actual normalized continuous real semivaluations on `A` bounded by `1` on a subring `Aplus`.
The ambient topology on `A → ℝ` is the pointwise topology, not the rational topology. -/
@[expose]
def realPointLocus (ι : K →+* A) (v : K → ℝ) (Aplus : Subring A) : Set (A → ℝ) :=
  {p | Laws ι v p ∧ Continuous p ∧ ∀ a ∈ Aplus, p a ≤ 1}

include distN in
theorem locus_eq_realPoint (Aplus : Subring A)
    (hplus : ∀ a ∈ Aplus, BddAbove (Set.range fun n : ℕ => N.value (a ^ n)))
    (h₁ : N.value 1 ≤ 1) (e₀ : Kˣ) (hc : 1 < v ↑e₀)
    (he : N.value (ι ↑e₀) ≤ v ↑e₀) (hi : N.value (ι ↑(e₀⁻¹)) ≤ (v ↑e₀)⁻¹) :
    locus ι v N = realPointLocus ι v Aplus := by
  let e : Aˣ := Units.map ι.toMonoidHom e₀
  ext p
  constructor
  · rintro ⟨l, hp⟩
    exact ⟨l, continuous_of_bounded l N distN hp,
      fun a ha => powerBounded_le_one l N hp (hplus a ha)⟩
  · rintro ⟨l, cont, _⟩
    have h : p e = v ↑e₀ := l.extBase _
    refine ⟨l, (continuous_iff_bounded l N distN h₁ e (h ▸ hc) ?_ ?_).mp cont⟩
    · rw [h]; exact he
    · rw [h]; exact hi

end Continuity

/-- The exact multiplicative map `A →*₀ ℝ≥0` underlying a rank-one `ℝ≥0`-valued valuation. -/
@[expose]
noncomputable def nnHom : A →*₀ ℝ≥0 where
  toFun a := ⟨p a, l.nonneg a⟩
  map_zero' := NNReal.coe_injective l.zero
  map_one' := NNReal.coe_injective l.one
  map_mul' a b := NNReal.coe_injective (l.mul a b)

theorem nn_ultra (a b : A) : nnHom l (a + b) ≤ max (nnHom l a) (nnHom l b) :=
  NNReal.coe_le_coe.mp (l.ultra a b)

theorem nn_continuous [PseudoMetricSpace A]
    (hd : ∀ a b : A, dist a b = N.value (a - b)) (hp : Bounded p N) :
    Continuous (nnHom l) :=
  (continuous_of_bounded l N hd hp).subtype_mk _

theorem nn_le_one (hp : Bounded p N) (Aplus : Subring A)
    (hap : ∀ a ∈ Aplus, BddAbove (Set.range fun n : ℕ => N.value (a ^ n)))
    (a : A) (ha : a ∈ Aplus) : nnHom l a ≤ 1 :=
  NNReal.coe_le_coe.mp (powerBounded_le_one l N hp (hap a ha))

theorem nn_comparisons (a b : A) : nnHom l a ≤ nnHom l b ↔ p a ≤ p b :=
  NNReal.coe_le_coe.symm

end RankOneRealization

namespace ResidueSupport

section Descent

variable {K : Type u} {A : Type v} {B : Type w} [Ring K] [Ring A] [Ring B]
  {ι : K →+* A} {j : K →+* B} {v : K → ℝ} {p : A → ℝ}

theorem congr_value (L : Laws ι v p) {a b : A} (h : p (a - b) = 0) : p a = p b := by
  have h' : p (b - a) = 0 := by rw [← neg_sub a b, L.neg, h]
  apply le_antisymm
  · simpa [h, max_eq_right (L.nonneg b)] using L.ultra (a - b) b
  · simpa [h', max_eq_right (L.nonneg a)] using L.ultra (b - a) a

/-- Purely algebraic faithful descent of a normalized seminorm along any surjective ring map whose
kernel equals the zero locus of `p`; no quotient topology or quotient norm is needed. -/
theorem existsUnique_faithful_descent (L : Laws ι v p) (f : A →+* B)
    (sur : Function.Surjective f) (F : f.comp ι = j)
    (ker : ∀ a, f a = 0 ↔ p a = 0) :
    ∃! d : B → ℝ, Laws j v d ∧ (∀ b, d b = 0 ↔ b = 0) ∧ ∀ a, d (f a) = p a := by
  classical
  let g (b : B) : A := (sur b).choose
  have fg (b : B) : f (g b) = b := (sur b).choose_spec
  let d (b : B) := p (g b)
  have ev (a : A) : d (f a) = p a := by
    apply congr_value L
    apply (ker _).mp
    rw [map_sub, fg, sub_self]
  have ld : Laws j v d := by
    refine ⟨fun b => L.nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_zero f, ev, L.zero]
    · rw [← map_one f, ev, L.one]
    · intro b c; obtain ⟨a, rfl⟩ := sur b; obtain ⟨a', rfl⟩ := sur c
      rw [← map_mul, ev, ev, ev, L.mul]
    · intro b; obtain ⟨a, rfl⟩ := sur b; rw [← map_neg, ev, ev, L.neg]
    · intro b c; obtain ⟨a, rfl⟩ := sur b; obtain ⟨a', rfl⟩ := sur c
      rw [← map_add, ev, ev, ev]; exact L.ultra _ _
    · intro c; rw [← F, RingHom.comp_apply, ev, L.extBase]
  refine ⟨d, ⟨ld, ?_, ev⟩, ?_⟩
  · intro b; obtain ⟨a, rfl⟩ := sur b; rw [ev]; exact (ker _).symm
  · intro d' h; funext b; obtain ⟨a, rfl⟩ := sur b; rw [h.2.2, ev]

/-- Comparing two normalized seminorms with the same zero locus reduces to uniqueness on their
common residue ring. -/
theorem eq_of_same_residue (L : Laws ι v p) {q : A → ℝ} (M : Laws ι v q)
    (f : A →+* B) (sur : Function.Surjective f) (F : f.comp ι = j)
    (ker : ∀ a, f a = 0 ↔ p a = 0) (common : ∀ a, p a = 0 ↔ q a = 0)
    (unique : ∀ d e : B → ℝ, Laws j v d → Laws j v e →
      (∀ b, d b = 0 ↔ b = 0) → (∀ b, e b = 0 ↔ b = 0) → d = e) : p = q := by
  obtain ⟨d, ⟨ld, fd, ed⟩, _⟩ := existsUnique_faithful_descent L f sur F ker
  obtain ⟨e, ⟨le, fe, ee⟩, _⟩ := existsUnique_faithful_descent M f sur F
    (fun a => (ker a).trans (common a))
  funext a
  rw [← ed a, ← ee a, unique d e ld le fd fe]

/-- Every nilpotent element lies in the kernel of every normalized multiplicative seminorm,
without boundedness or topology hypotheses. -/
theorem nil_eval (L : Laws ι v p) {a : A} (h : IsNilpotent a) : p a = 0 := by
  obtain ⟨n, hn⟩ := h
  have e : p a ^ n = 0 := by rw [← L.pow, hn, L.zero]
  by_contra hz
  exact (pow_ne_zero n hz) e

end Descent

section SplitZeroDim

variable {K : Type u} {A : Type v} [CommRing K] [CommRing A]
  {ι : K →+* A} {v : K → ℝ} {p : A → ℝ}

/-- If finitely many `K`-points `r i : A →+* K` split `ι` and their joint kernel consists of
nilpotents, then every normalized seminorm extending `v` is evaluation at one of those `K`-points.
No reducedness or ring-product decomposition is assumed. -/
theorem exists_eval_of_joint_nilpotence {I : Type w} [Fintype I]
    (L : Laws ι v p) (r : I → A →+* K) (split : ∀ i, (r i).comp ι = RingHom.id K)
    (joint : ∀ a : A, (∀ i, r i a = 0) → IsNilpotent a) :
    ∃ i, ∀ a, p a = v (r i a) := by
  classical
  let M : A →* ℝ := ⟨⟨p, L.one⟩, L.mul⟩
  have some_kernel : ∃ i, ∀ a, r i a = 0 → p a = 0 := by
    by_contra! h
    choose x hx hpx using h
    let b := ∏ i, x i
    have hb (i : I) : r i b = 0 := by
      change r i (∏ j, x j) = 0
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (hx i)
    have hn : p b = 0 := nil_eval L (joint b hb)
    have hne : M b ≠ 0 := by
      change M (∏ i, x i) ≠ 0
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => hpx i)
    exact hne hn
  obtain ⟨i, hi⟩ := some_kernel
  refine ⟨i, fun a => ?_⟩
  rw [← L.extBase (r i a)]
  apply congr_value L
  apply hi
  have comm := DFunLike.congr_fun (split i) (r i a)
  change r i (ι (r i a)) = r i a at comm
  rw [map_sub, comm, sub_self]

/-- With the pointwise topology, a ring with finitely many splitting `K`-points whose joint kernel
is nilpotent has a finite discrete bounded spectrum for every control `N`. -/
theorem finite_discrete_of_joint_nilpotence {I : Type w} [Fintype I]
    (r : I → A →+* K) (split : ∀ i, (r i).comp ι = RingHom.id K)
    (joint : ∀ a : A, (∀ i, r i a = 0) → IsNilpotent a) (N : Control A) :
    Finite (Points ι v N) ∧ DiscreteTopology (Points ι v N) := by
  classical
  let choosePoint (x : Points ι v N) :=
    (exists_eval_of_joint_nilpotence x.2.1 r split joint).choose
  have heval (x : Points ι v N) :=
    (exists_eval_of_joint_nilpotence x.2.1 r split joint).choose_spec
  have inj : Function.Injective choosePoint := by
    intro x y h
    apply Subtype.ext; funext a
    rw [heval x a, heval y a]
    exact congrArg (fun i => v (r i a)) h
  let : Finite (Points ι v N) := Finite.of_injective choosePoint inj
  exact ⟨inferInstance, inferInstance⟩

/-- Covering dimension `≤ 0` for the split zero-dimensional spectrum. -/
theorem hasCoveringDimLE_zero_of_joint_nilpotence {I : Type w} [Fintype I]
    (r : I → A →+* K) (split : ∀ i, (r i).comp ι = RingHom.id K)
    (joint : ∀ a : A, (∀ i, r i a = 0) → IsNilpotent a) (N : Control A) :
    HasCoveringDimLE (Points ι v N) 0 := by
  have : DiscreteTopology (Points ι v N) :=
    (finite_discrete_of_joint_nilpotence r split joint N).2
  exact hasCoveringDimLE_zero_of_discrete (Points ι v N)

end SplitZeroDim

section GeneralZeroDim

/-- The support ideal `{a : A | p a = 0}` of a normalized multiplicative nonarchimedean seminorm on
a commutative ring. -/
@[expose]
def supportIdeal {K : Type u} {A : Type v} [Ring K] [CommRing A]
    {ι : K →+* A} {v : K → ℝ} {p : A → ℝ} (L : Laws ι v p) : Ideal A where
  carrier := {a : A | p a = 0}
  add_mem' {a b} ha hb := by
    apply le_antisymm _ (L.nonneg _)
    calc p (a + b) ≤ max (p a) (p b) := L.ultra a b
      _ = 0 := by rw [show p a = 0 from ha, show p b = 0 from hb, max_self]
  zero_mem' := L.zero
  smul_mem' c {a} ha := by
    change p (c * a) = 0
    rw [L.mul, ha, mul_zero]

theorem supportIdeal_isPrime {K : Type u} {A : Type v} [Ring K] [CommRing A]
    {ι : K →+* A} {v : K → ℝ} {p : A → ℝ} (L : Laws ι v p) :
    (supportIdeal L).IsPrime := by
  constructor
  · intro htop
    have h1 : (1 : A) ∈ supportIdeal L := htop.symm ▸ Submodule.mem_top
    have : (1 : ℝ) = 0 := L.one.symm.trans h1
    exact one_ne_zero this
  · intro a b hab
    change p (a * b) = 0 at hab
    rw [L.mul] at hab
    exact mul_eq_zero.mp hab

/-- The prime-spectrum support map sending a bounded seminorm to its zero-locus prime ideal. -/
@[expose]
def supportPrime {K : Type u} {A : Type v} [Ring K] [CommRing A]
    {ι : K →+* A} {v : K → ℝ} {N : Control A} (x : Points ι v N) : PrimeSpectrum A :=
  ⟨supportIdeal x.2.1, supportIdeal_isPrime x.2.1⟩

private noncomputable def mulAlgebraNormOfLaws {K : Type u} {L : Type v}
    [NontriviallyNormedField K] [Field L] [Algebra K L]
    {d : L → ℝ} (ld : Laws (algebraMap K L) (fun c => ‖c‖) d)
    (fd : ∀ b, d b = 0 ↔ b = 0) : MulAlgebraNorm K L where
  toFun := d
  map_zero' := ld.zero
  add_le' x y := (ld.ultra x y).trans
    (max_le (le_add_of_nonneg_right (ld.nonneg y)) (le_add_of_nonneg_left (ld.nonneg x)))
  neg' := ld.neg
  map_one' := ld.one
  map_mul' := ld.mul
  smul' c x := by
    rw [Algebra.smul_def, ld.mul, ld.extBase]
  eq_zero_of_map_eq_zero' x hx := (fd x).mp hx

/-- **General nonsplit zero-dimensional uniqueness**: on a finite-dimensional commutative algebra
`A` over a complete nontrivially normed field `K` (possibly nonsplit and nonreduced), two
normalized multiplicative nonarchimedean seminorms extending `‖·‖_K` with the same support ideal
are equal. -/
theorem eq_of_same_supportIdeal_finiteDimensional
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type v} [CommRing A] [Algebra K A] [Module.Finite K A]
    {p q : A → ℝ} (lp : Laws (algebraMap K A) (fun c => ‖c‖) p)
    (lq : Laws (algebraMap K A) (fun c => ‖c‖) q)
    (hsupp : supportIdeal lp = supportIdeal lq) : p = q := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  let P : Ideal A := supportIdeal lp
  have : P.IsPrime := supportIdeal_isPrime lp
  have : P.IsMaximal := IsArtinianRing.isMaximal_of_isPrime P
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  have : Module.Finite K (A ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ K P).toLinearMap Ideal.Quotient.mk_surjective
  have : Algebra.IsAlgebraic K (A ⧸ P) := Algebra.IsAlgebraic.of_finite K (A ⧸ P)
  refine eq_of_same_residue lp lq (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective rfl
    (fun a => Ideal.Quotient.eq_zero_iff_mem)
    (fun a => by
      change a ∈ supportIdeal lp ↔ a ∈ supportIdeal lq
      rw [hsupp]) ?_
  intro d e ld le fd fe
  have hnorm : mulAlgebraNormOfLaws ld fd = mulAlgebraNormOfLaws le fe :=
    MulAlgebraNorm.unique _ _
  funext b
  exact congrArg (fun f : MulAlgebraNorm K (A ⧸ P) => f b) hnorm

/-- Support is injective on the bounded spectrum of any finite-dimensional commutative algebra over
a complete nontrivially normed field. -/
theorem supportPrime_injective_of_finiteDimensional
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type v} [CommRing A] [Algebra K A] [Module.Finite K A]
    (N : Control A) :
    Function.Injective
      (supportPrime (ι := algebraMap K A) (v := fun c => ‖c‖) (N := N)) := by
  intro x y h
  apply Subtype.ext
  exact eq_of_same_supportIdeal_finiteDimensional x.2.1 y.2.1
    (congrArg PrimeSpectrum.asIdeal h)

/-- **General nonsplit dimension-zero finiteness and discreteness**: for any finite-dimensional
commutative algebra `A` over a complete nontrivially normed field `K` and any control `N`, the
bounded spectrum `Points (algebraMap K A) (fun c => ‖c‖) N` is finite and discrete. -/
theorem finite_discrete_of_finiteDimensional
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type v} [CommRing A] [Algebra K A] [Module.Finite K A]
    (N : Control A) :
    Finite (Points (algebraMap K A) (fun c => ‖c‖) N) ∧
      DiscreteTopology (Points (algebraMap K A) (fun c => ‖c‖) N) := by
  have : IsArtinianRing A := isArtinian_of_tower K inferInstance
  have : Finite (Points (algebraMap K A) (fun c => ‖c‖) N) :=
    Finite.of_injective _ (supportPrime_injective_of_finiteDimensional N)
  exact ⟨inferInstance, inferInstance⟩

/-- Covering dimension `≤ 0` for the bounded spectrum of any finite-dimensional commutative algebra
over a complete nontrivially normed field. -/
theorem hasCoveringDimLE_zero_of_finiteDimensional
    {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
    {A : Type v} [CommRing A] [Algebra K A] [Module.Finite K A]
    (N : Control A) :
    HasCoveringDimLE (Points (algebraMap K A) (fun c => ‖c‖) N) 0 := by
  have : DiscreteTopology (Points (algebraMap K A) (fun c => ‖c‖) N) :=
    (finite_discrete_of_finiteDimensional N).2
  exact hasCoveringDimLE_zero_of_discrete _

end GeneralZeroDim

end ResidueSupport

namespace FiniteImage

variable {I X : Type u} [TopologicalSpace X] (E : I → C(X, ℝ))

/-- Evaluation of a finite subfamily `s : Finset I` of continuous real functions at `x : X`. -/
@[expose]
def coord (s : Finset I) (x : X) (i : s) : ℝ := E i.1 x

/-- The actual finite evaluation image of `X` in `s → ℝ`, with the subspace topology. -/
abbrev Stage (s : Finset I) := Set.range (coord E s)

/-- The canonical continuous surjection from `X` onto its finite evaluation stage `Stage E s`. -/
@[expose]
def evaluate (s : Finset I) : C(X, Stage E s) :=
  ⟨fun x => ⟨_, ⟨x, rfl⟩⟩, (continuous_pi fun i : s => (E i.1).continuous).subtype_mk _⟩

/-- Projection from a larger finite stage `Stage E t` to a smaller stage `Stage E s` for `s ⊆ t`. -/
@[expose]
def restrict {s t : Finset I} (h : s ⊆ t) : C(Stage E t, Stage E s) where
  toFun z := ⟨fun i => z.1 ⟨i.1, h i.2⟩, by obtain ⟨_, ⟨x, rfl⟩⟩ := z; exact ⟨x, rfl⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i : s =>
      (continuous_apply (A := fun _ : t => ℝ) (⟨i.1, h i.2⟩ : t)).comp
        (continuous_subtype_val (p := fun y : t → ℝ => y ∈ Stage E t))

/-- The cofiltered `TopCat` diagram of finite evaluation images indexed by `(Finset I)ᵒᵖ`. -/
@[expose]
def diagram : (Finset I)ᵒᵖ ⥤ TopCat.{u} where
  obj s := TopCat.of (Stage E s.unop)
  map h := TopCat.ofHom (restrict E (leOfHom h.unop))
  map_id _ := by ext x i; rfl
  map_comp _ _ := by ext x i; rfl

/-- The canonical cone with apex `TopCat.of X` over `diagram E`. -/
@[expose]
def cone : Cone (diagram E) where
  pt := TopCat.of X
  π := { app s := TopCat.ofHom (evaluate E s.unop), naturality _ _ _ := by ext x; rfl }

/-- For any compact space `X` with a separating family `E` of continuous real functions, the
canonical cone over the diagram of finite evaluation images is a limit cone in `TopCat`. -/
noncomputable def isLimit [CompactSpace X]
    (sep : ∀ x y : X, (∀ i, E i x = E i y) → x = y) : IsLimit (cone E) := by
  classical
  let L := TopCat.limitCone.{u, u} (diagram E)
  let hL := TopCat.limitConeIsLimit.{u, u} (diagram E)
  letI ht (s : (Finset I)ᵒᵖ) : T2Space ((diagram E).obj s) :=
    inferInstanceAs (T2Space (Stage E s.unop))
  haveI : T2Space L.pt :=
    inferInstanceAs (T2Space {z : ∀ s, (diagram E).obj s |
      ∀ {i j} (f : i ⟶ j), (diagram E).map f (z i) = z j})
  let f : TopCat.of X ⟶ L.pt := hL.lift (cone E)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply sep x y
      intro i
      exact congrArg (fun z : L.pt => (z.1 (op ({i} : Finset I))).1 ⟨i, by simp⟩) hxy
    · intro z
      let F (s : Finset I) : Set X := {x | evaluate E s x = z.1 (op s)}
      have cl (s) : IsClosed (F s) := isClosed_eq (evaluate E s).continuous continuous_const
      have hn (s) : (F s).Nonempty := by
        obtain ⟨x, hx⟩ := (z.1 (op s)).2
        exact ⟨x, Subtype.ext hx⟩
      have sub {s t : Finset I} (hst : s ⊆ t) : F t ⊆ F s := by
        intro x hx
        have compat := z.2 ((homOfLE hst).op)
        exact (congrArg (restrict E hst) hx).trans compat
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
        (fun s t => ⟨s ∪ t, sub Finset.subset_union_left, sub Finset.subset_union_right⟩)
        hn (fun s => (cl s).isCompact) cl
      exact ⟨x, Subtype.ext (funext fun s => Set.mem_iInter.mp hx s.unop)⟩
  let e : X ≃ₜ L.pt := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    f.hom.continuous
  let eC : cone E ≅ L := Limits.Cone.ext (TopCat.isoOfHomeo e) fun s => by ext x; rfl
  exact IsLimit.ofIsoLimit hL eC.symm

theorem stageCompact [CompactSpace X] (s : Finset I) : CompactSpace (Stage E s) :=
  isCompact_iff_compactSpace.mp
    (isCompact_range (continuous_pi fun i : s => (E i.1).continuous))

theorem indexCofiltered : IsCofiltered (Finset I)ᵒᵖ := by
  classical
  exact inferInstance

end FiniteImage

section ClippedLimit

variable {K : Type u} {A : Type v} [Ring K] [Ring A]
  (ι : K →+* A) (vK : K → ℝ) (N : Control A)

/-- Clipped evaluation coordinate `p ↦ max (c ^ m) (p a)` on the bounded seminorm spectrum. -/
@[expose]
noncomputable def clipped (c : ℝ) (i : A × ℕ) : C(Points ι vK N, ℝ) :=
  ⟨fun p => max (c ^ i.2) (p.1 i.1),
    continuous_const.max ((continuous_apply i.1).comp continuous_subtype_val)⟩

/-- Clipped coordinates separate all points of `Points ι vK N` whenever `c < 1`, even when
evaluations vanish. -/
theorem clipped_separates {c : ℝ} (hc : c < 1) (p q : Points ι vK N)
    (h : ∀ i, clipped ι vK N c i p = clipped ι vK N c i q) : p = q := by
  apply Subtype.ext
  funext a
  have neq {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
      ∃ m : ℕ, max (c ^ m) x < max (c ^ m) y := by
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt hx hxy) hc
    exact ⟨m, lt_of_lt_of_le (max_lt hm hxy) (le_max_right _ _)⟩
  rcases lt_trichotomy (p.1 a) (q.1 a) with hpq | hpq | hpq
  · obtain ⟨m, hm⟩ := neq (p.2.1.nonneg a) hpq
    exact (hm.ne (h (a, m))).elim
  · exact hpq
  · obtain ⟨m, hm⟩ := neq (q.2.1.nonneg a) hpq
    exact (hm.ne (h (a, m)).symm).elim

/-- `Points ι vK N` is the cofiltered `TopCat` limit of its finite clipped evaluation images. -/
noncomputable def clippedIsLimit {c : ℝ} (hc : c < 1) :
    IsLimit (FiniteImage.cone (clipped ι vK N c)) := by
  letI := (compact_t2 ι vK N).1
  exact FiniteImage.isLimit _ (clipped_separates ι vK N hc)

/-- Book covering-dimension consumer: if every finite clipped evaluation image has covering
dimension `≤ n`, then the entire bounded seminorm spectrum `Points ι vK N` has covering
dimension `≤ n` (via HTT Remark 7.2.3.3 `hasCoveringDimLE_of_isCofilteredLimit_compactT2`). -/
theorem hasCoveringDimLE_of_clippedStages {c : ℝ} (hc : c < 1) {n : ℕ}
    (hDim : ∀ s : Finset (A × ℕ), HasCoveringDimLE (FiniteImage.Stage (clipped ι vK N c) s) n) :
    HasCoveringDimLE (Points ι vK N) n := by
  classical
  have : IsCofiltered (Finset (A × ℕ))ᵒᵖ := FiniteImage.indexCofiltered
  exact hasCoveringDimLE_of_isCofilteredLimit_compactT2.{v, v, v}
    (D := FiniteImage.diagram (clipped ι vK N c))
    (hComp := fun s => FiniteImage.stageCompact (clipped ι vK N c) s.unop)
    (hT2 := fun s => inferInstanceAs (T2Space (FiniteImage.Stage (clipped ι vK N c) s.unop)))
    (hDim := fun s => hDim s.unop)
    (clippedIsLimit ι vK N hc)

end ClippedLimit

namespace ThresholdCharts

variable {I : Type u} {X : Type v} [TopologicalSpace X] (v : I → C(X, ℝ)) (b : I → ℝ)

/-- The closed threshold chart cut out by `b i ≤ v i x` on active indices (`t i = true`) and
`v i x ≤ b i` on inactive indices (`t i = false`). -/
@[expose]
def chart (t : I → Bool) : Set X :=
  ⋂ i, if t i = true then {x | b i ≤ v i x} else {x | v i x ≤ b i}

theorem chartClosed (t : I → Bool) : IsClosed (chart v b t) := by
  apply isClosed_iInter; intro i
  split
  · exact isClosed_le continuous_const (v i).continuous
  · exact isClosed_le (v i).continuous continuous_const

theorem chartCompact [CompactSpace X] (t : I → Bool) : IsCompact (chart v b t) :=
  (chartClosed v b t).isCompact

/-- On chart `t`, active coordinates evaluate `v i x` and inactive coordinates are fixed to `b i`. -/
@[expose]
def coordinates (t : I → Bool) (x : X) (i : I) : ℝ :=
  if t i = true then v i x else b i

theorem coordinatesContinuous (t : I → Bool) : Continuous (coordinates v b t) := by
  apply continuous_pi; intro i
  by_cases h : t i = true
  · simpa [coordinates, h] using (v i).continuous
  · simpa [coordinates, h] using (continuous_const : Continuous fun _ : X => b i)

theorem coordinates_eq {t : I → Bool} {x : X} (hx : x ∈ chart v b t) :
    coordinates v b t x = fun i => max (b i) (v i x) := by
  funext i
  have hi := Set.mem_iInter.mp hx i
  by_cases h : t i = true
  · simp [coordinates, h, max_eq_right (by simpa [h] using hi : b i ≤ v i x)]
  · simp [coordinates, h, max_eq_left (by simpa [h] using hi : v i x ≤ b i)]

/-- Exact decomposition of the clipped evaluation range into the union of threshold chart images. -/
theorem clipped_range :
    Set.range (fun (x : X) i => max (b i) (v i x)) =
      ⋃ t : I → Bool, coordinates v b t '' chart v b t := by
  classical
  ext y; constructor
  · rintro ⟨x, rfl⟩
    let t : I → Bool := fun i => decide (b i ≤ v i x)
    have hx : x ∈ chart v b t := by
      apply Set.mem_iInter.mpr; intro i
      by_cases h : b i ≤ v i x
      · simp [t, h]
      · simp [t, h, le_of_not_ge h]
    exact Set.mem_iUnion.mpr ⟨t, x, hx, coordinates_eq v b hx⟩
  · intro hy
    obtain ⟨t, x, hx, rfl⟩ := Set.mem_iUnion.mp hy
    exact ⟨x, (coordinates_eq v b hx).symm⟩

theorem chartImageCompact [CompactSpace X] (t : I → Bool) :
    IsCompact (coordinates v b t '' chart v b t) :=
  (chartCompact v b t).image (coordinatesContinuous v b t)

/-- Book finite closed-sum consumer: for finite `I` and compact `X`, if every threshold chart image
has covering dimension `≤ n`, then the entire clipped evaluation image has covering dimension `≤ n`
(via `HasCoveringDimLE.iUnion_finset_isClosed`). -/
theorem hasCoveringDimLE_clipped_range [CompactSpace X] [Fintype I] {n : ℕ}
    (hDim : ∀ t : I → Bool, HasCoveringDimLE (coordinates v b t '' chart v b t) n) :
    HasCoveringDimLE (Set.range (fun (x : X) i => max (b i) (v i x))) n := by
  classical
  let R := Set.range (fun (x : X) i => max (b i) (v i x))
  have hContR : Continuous (fun (x : X) i => max (b i) (v i x)) :=
    continuous_pi fun i => continuous_const.max (v i).continuous
  have : CompactSpace R := isCompact_iff_compactSpace.mp (isCompact_range hContR)
  let K (t : I → Bool) : Set R :=
    Subtype.val ⁻¹' (coordinates v b t '' chart v b t)
  have hSub (t : I → Bool) : coordinates v b t '' chart v b t ⊆ R := by
    dsimp only [R]
    rw [clipped_range v b]
    exact Set.subset_iUnion (fun s => coordinates v b s '' chart v b s) t
  have hClosed (t : I → Bool) : IsClosed (K t) :=
    ((chartImageCompact v b t).isClosed).preimage continuous_subtype_val
  have hCov : (⋃ t ∈ (Finset.univ : Finset (I → Bool)), K t) = Set.univ := by
    ext ⟨y, hy⟩
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion, Set.mem_univ, iff_true]
    change y ∈ Set.range (fun (x : X) i => max (b i) (v i x)) at hy
    rw [clipped_range v b] at hy
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hy
    exact ⟨t, ht⟩
  refine HasCoveringDimLE.iUnion_finset_isClosed (Finset.univ : Finset (I → Bool)) K
    (fun t _ => hClosed t) hCov (fun t _ => ?_)
  let e : K t ≃ₜ (coordinates v b t '' chart v b t) :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun z => ⟨⟨z.1, hSub t z.2⟩, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact (hDim t).of_homeomorph e.symm

end ThresholdCharts

section ProductSpectrum

variable {K : Type u} [Ring K] {v : K → ℝ} (l : Laws (RingHom.id K) v v)

/-- The diagonal ring homomorphism `K →+* K × K`. -/
@[expose]
def diagonal (K : Type u) [Ring K] : K →+* K × K :=
  (RingHom.id K).prod (RingHom.id K)

/-- The `max` control on `K × K` induced by a base seminorm `v` satisfying `Laws (RingHom.id K) v v`. -/
@[expose]
def productControl : Control (K × K) where
  value a := max (v a.1) (v a.2)
  nonneg a := (l.nonneg _).trans (le_max_left _ _)
  mul_le a b := by
    change max (v (a.1 * b.1)) (v (a.2 * b.2)) ≤ _
    rw [l.mul, l.mul]
    refine max_le ?_ ?_
    · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (l.nonneg _)
        ((l.nonneg _).trans (le_max_left _ _))
    · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (l.nonneg _)
        ((l.nonneg _).trans (le_max_right _ _))

/-- The bounded seminorm spectrum of `K × K` over `K` with `max` control. -/
abbrev ProductPoints := Points (diagonal K) v (productControl l)

/-- The point of `ProductPoints l` given by projection onto the first coordinate. -/
@[expose]
def leftPoint : ProductPoints l :=
  ⟨v ∘ Prod.fst, l.comp (RingHom.fst K K) rfl, ⟨1, zero_le_one, fun z => by
    change v z.1 ≤ 1 * max (v z.1) (v z.2)
    rw [one_mul]
    exact le_max_left _ _⟩⟩

/-- The point of `ProductPoints l` given by projection onto the second coordinate. -/
@[expose]
def rightPoint : ProductPoints l :=
  ⟨v ∘ Prod.snd, l.comp (RingHom.snd K K) rfl, ⟨1, zero_le_one, fun z => by
    change v z.2 ≤ 1 * max (v z.1) (v z.2)
    rw [one_mul]
    exact le_max_right _ _⟩⟩

theorem left_ne_right : leftPoint l ≠ rightPoint l := by
  intro h
  have e := congrArg (fun q : ProductPoints l => q.val (1, 0)) h
  change v 1 = v 0 at e
  rw [l.one, l.zero] at e
  exact one_ne_zero e

theorem product_dichotomy (q : ProductPoints l) : q = leftPoint l ∨ q = rightPoint l := by
  have law := q.property.1
  let e : K × K := (1, 0)
  let d : K × K := (0, 1)
  by_cases he : q.val e = 0
  · have hd : q.val d ≠ 0 := by
      intro z
      have hp := law.ultra e d
      have hs : e + d = 1 := by ext <;> simp [e, d]
      rw [hs, law.one, he, z, max_self] at hp
      exact (not_le_of_gt zero_lt_one) hp
    right
    apply Subtype.ext
    funext z
    apply mul_right_cancel₀ hd
    change q.val z * q.val d = v z.2 * q.val d
    rw [← law.extBase z.2, ← law.mul, ← law.mul]
    apply congrArg q.val
    ext <;> simp [diagonal, d]
  · left
    apply Subtype.ext
    funext z
    apply mul_right_cancel₀ he
    change q.val z * q.val e = v z.1 * q.val e
    rw [← law.extBase z.1, ← law.mul, ← law.mul]
    apply congrArg q.val
    ext <;> simp [diagonal, e]

/-- Both points are attained and the pointwise topology on `ProductPoints l` is homeomorphic to the
discrete two-point space `Bool`. -/
noncomputable def product_homeo : Bool ≃ₜ ProductPoints l := by
  let f : Bool → ProductPoints l := fun b => if b then rightPoint l else leftPoint l
  have inj : Function.Injective f := by
    intro a b eq
    cases a <;> cases b <;> try rfl
    · exact False.elim (left_ne_right l eq)
    · exact False.elim (left_ne_right l eq.symm)
  have sur : Function.Surjective f := by
    intro z
    obtain hz | hz := product_dichotomy l z
    · exact ⟨false, hz.symm⟩
    · exact ⟨true, hz.symm⟩
  let e : Bool ≃ ProductPoints l := Equiv.ofBijective f ⟨inj, sur⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) continuous_of_discreteTopology

/-- The trivial nonarchimedean valuation `0 ↦ 0`, `x ≠ 0 ↦ 1` on any field `F`. -/
@[expose]
def trivialValue (F : Type u) [Field F] [DecidableEq F] (x : F) : ℝ :=
  if x = 0 then 0 else 1

theorem trivialLaws (F : Type u) [Field F] [DecidableEq F] :
    Laws (RingHom.id F) (trivialValue F) (trivialValue F) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · intro a; by_cases h : a = 0 <;> simp [trivialValue, h]
  · simp [trivialValue]
  · simp [trivialValue]
  · intro a b
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [trivialValue, ha, hb]
  · intro a; simp [trivialValue]
  · intro a b
    by_cases ha : a = 0
    · subst a; simp [trivialValue]
    by_cases hb : b = 0
    · subst b; simp [trivialValue]
    by_cases hc : a + b = 0 <;> simp [trivialValue, ha, hb, hc]

end ProductSpectrum

end BoundedSpectrum

end HigherToposTheory
