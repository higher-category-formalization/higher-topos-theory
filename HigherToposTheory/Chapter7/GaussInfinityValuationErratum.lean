module

public import HigherToposTheory.Chapter7.GaussPolynomialCompletion
public import HigherToposTheory.Chapter7.CalibratedValuationSpectrum
public import HigherToposTheory.Chapter7.RationalValuationTopology
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.PrimeMultiplicity
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.FieldTheory.RatFunc.Valuation
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Source-erratum for HTT `(ZR3)` before Proposition 7.3.6.10: Gauss-infinity rank-2 valuation
and exact Gauss specialization fiber on `ℚ_p⟨T⟩`

In [HTT](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802) (April 9, 2017 IAS edition,
printed p. 784 / PDF p. 802; arXiv edition PDF p. 618), item `(ZR3)` before Proposition 7.3.6.10
states that the Zariski–Riemann space `X_ZR` of an affinoid rigid space `X = Sp(A)` can be
identified with the set of isomorphism classes of continuous multiplicative seminorms
`A → M ∪ {∞}` whose restriction to the base field `K` coincides with `|·|_K`, without stating
the boundedness condition on power-bounded elements `A°` (`v(a) ≥ 0` for all `a ∈ A°`,
multiplicatively `|a| ≤ 1`).

This module formalizes the concrete counterexample and exact Gauss-fiber classification due to
`@Yonoha` in
[Hub #4075](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4075)
and
[Hub #4075 comment](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4075#issuecomment-8042872912)
(tracked under work unit Hub #4665):

1. **Strict affinoid unit disk `TateDisk p = GaussCompletion ℚ_[p] Unit`**:
   For every prime `p`, the completion `A = ℚ_p⟨T⟩` of `MvPolynomial Unit ℚ_[p]` in the
   unit-radius Gauss norm is an integral domain (`IsDomain (TateDisk p)`) whose Gauss norm is
   multiplicative (`norm_mul_eq`), takes values in `{0} ∪ p ^ ℤ`, and identifies the closed unit
   ball `powerBoundedSubring p` with the literal set of power-bounded elements
   (`mem_powerBoundedSubring_iff_powerBounded`). Reduction modulo `{‖f‖ < 1}` yields a surjective
   ring homomorphism `reduce : powerBoundedSubring p →+* Polynomial (ZMod p)`.
2. **Gauss-infinity rank-2 counterexample `vInf p` to raw `(ZR3)`**:
   For nonzero `f ∈ ℚ_p⟨T⟩`, `vInf p f = (m(f), -deg P_f) ∈ ℤ ×ₗ ℤ` defines a bundled
   `AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ))` that is continuous into the order topology of
   `WithTop (ℤ ×ₗ ℤ)` (`vInf_continuous`, with open strict valuation balls `vInf_balls_open` and
   local constancy on `A \ {0}`), restricts to the scalar `p`-adic valuation on `ℚ_[p]`
   (`vInf_scalar`, `vInf_scalar_le_iff`), and coarsens under `CalibratedValuationSpectrum` to the
   rank-1 Gauss seminorm (`calibratedSeminorm_gaussRefinement`). Nevertheless `T = coord p ∈ A°`
   satisfies `vInf p (coord p) = (0, -1) < 0` (`vInf_coord`, `vInf_not_bounded_on_powerBounded`),
   and no equivalent valuation into any ordered value monoid can repair this
   (`vInf_equiv_not_bounded`).
3. **Direct rational-site incompatibility (`(ZR1)`) and positive contrast `vZero p`**:
   The rational subdomain `domain v 1 [1, coord p]` has unit denominator and unit numerator ideal
   (`unitDiskAdmits`) and contains every `A°`-bounded valuation (`mem_unitDiskDomain_of_powerBounded`),
   yet excludes `vInf p` (`not_mem_unitDiskDomain_vInf`). By contrast, the refinement
   `vZero p f = (m(f), ord_T P_f)` is bounded on `A°` (`vZero_bounded_on_powerBounded`), lies in
   `domain v 1 [1, coord p]`, and has the exact same rank-1 Gauss coarsening
   (`calibratedSeminorm_vInf_eq_calibratedSeminorm_vZero`), showing that rank-1 coarsening / the
   separated Berkovich quotient cannot detect the defect.
4. **Complete arbitrary-rank classification and exact Gauss specialization fibers**:
   In the rational comparison topology, the rank-1 Gauss point `η` has no strict generization
   (`gaussAddVal_no_strict_generization`), and every valuation of arbitrary value-group rank
   specializing from `η` is equivalent to a unique member of the explicit family
   `fiberValuation p : RawGaussFiber p → AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ))`
   (`existsUnique_fiberValuation_isEquiv`), with `A°`-boundedness holding iff the point is not
   `infPoint p` (`powerBounded_iff_ne_inf_of_isEquiv`). Endowed with
   `RationalValuationTopology.rationalTopology (fiberValuation p)`, the raw Gauss specialization
   closure `closure {η}_raw = RawGaussFiber p` (`closure_eta_raw`) is homeomorphic to
   `|ℙ¹_{𝔽_p}| = ProjLine p = ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))`
   (`rawFiberHomeoProj`), while the bounded `Spa(A, A°)` specialization closure `BoundedGaussFiber p`
   (`closure_eta_bounded`) is homeomorphic to `|𝔸¹_{𝔽_p}| = PrimeSpectrum (Polynomial (ZMod p))`
   (`boundedFiberHomeo`), with the bounded inclusion matching the standard affine open
   `basicOpen (X 0)` (`boundedFiber_image_eq_basicOpen`, `rawFiberHomeoProj_subtype_val`) and the
   second affine chart `domain (fiberValuation p) (coord p) [1, coord p]` recovering `infPoint p`
   and covering `|ℙ¹_{𝔽_p}|` (`infPoint_mem_infChartDomain`, `unitDiskDomain_union_infChartDomain`).

### Scope Honesty
This formalization clarifies and refutes the raw printed point description `(ZR3)` when the
boundedness condition on `A°` is omitted. It is **not** a counterexample to HTT Proposition
7.3.6.10 on the actual Zariski–Riemann space `X_ZR = Spa(A, A°)`.
-/

public section

open Filter Set Topology NNReal
open HigherToposTheory.GaussPolynomialCompletion
open HigherToposTheory.NormalizedRealCoarsening
open HigherToposTheory.CalibratedValuationSpectrum
open HigherToposTheory.RationalValuationTopology
open HigherToposTheory.BoundedSpectrum

namespace HigherToposTheory.GaussInfinityValuationErratum

noncomputable section

variable (p : ℕ) [Fact p.Prime]

private theorem norm_sub_le_max_ultra {R : Type*} [NormedAddCommGroup R] [IsUltrametricDist R]
    (x y : R) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private theorem real_mul_le_one {a b : ℝ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb0 ha).trans hb

private theorem padic_norm_natCast_le_one (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

/-! ### Section 1: The strict `p`-adic affinoid unit disk `ℚ_p⟨T⟩` -/

/-- The strict `p`-adic affinoid unit disk `A = ℚ_p⟨T⟩`, realized as the Book's
Gauss-norm completion of `MvPolynomial Unit ℚ_[p]`. -/
abbrev TateDisk := GaussCompletion ℚ_[p] Unit

/-- Scalar inclusion `ℚ_p →+* ℚ_p⟨T⟩`. -/
abbrev scalar : ℚ_[p] →+* TateDisk p :=
  GaussPolynomialCompletion.C ℚ_[p] Unit

/-- Coordinate element `T ∈ ℚ_p⟨T⟩`. -/
abbrev coord : TateDisk p :=
  GaussPolynomialCompletion.X ℚ_[p] ()

/-- The closed unit ball `A° = {f ∈ ℚ_p⟨T⟩ | ‖f‖ ≤ 1}` as a subring of `TateDisk p`. -/
@[expose] def powerBoundedSubring : Subring (TateDisk p) where
  carrier := {f : TateDisk p | ‖f‖ ≤ 1}
  mul_mem' {f g} hf hg :=
    (norm_mul_le f g).trans ((mul_le_of_le_one_left (norm_nonneg g) hf).trans hg)
  one_mem' := by
    change ‖(1 : TateDisk p)‖ ≤ 1
    have h1 : (1 : TateDisk p) = scalar p 1 := (map_one (scalar p)).symm
    rw [h1, norm_C, norm_one]
  add_mem' {f g} hf hg := (IsUltrametricDist.norm_add_le_max f g).trans (max_le hf hg)
  zero_mem' := by simp
  neg_mem' {f} hf := by simpa only [mem_ofPred_eq, norm_neg] using hf

@[simp]
theorem mem_powerBoundedSubring (f : TateDisk p) :
    f ∈ powerBoundedSubring p ↔ ‖f‖ ≤ 1 := Iff.rfl

private theorem norm_one_tateDisk : ‖(1 : TateDisk p)‖ = 1 := by
  have h1 : (1 : TateDisk p) = scalar p 1 := (map_one (scalar p)).symm
  rw [h1, norm_C, norm_one]

@[simp]
theorem norm_coord : ‖coord p‖ = 1 := by
  have h := norm_X_pow (A := ℚ_[p]) (I := Unit) () 1
  simpa only [pow_one, norm_one] using h

@[simp]
theorem norm_coord_pow (n : ℕ) : ‖coord p ^ n‖ = 1 := by
  have h := norm_X_pow (A := ℚ_[p]) (I := Unit) () n
  simpa only [norm_one] using h

theorem coord_mem_powerBoundedSubring : coord p ∈ powerBoundedSubring p := by
  simp

theorem coord_ne_zero : coord p ≠ 0 := by
  intro h
  have h1 := norm_coord p
  rw [h, norm_zero] at h1
  norm_num at h1

theorem scalar_ne_zero {a : ℚ_[p]} (ha : a ≠ 0) : scalar p a ≠ 0 := by
  intro h
  have h1 : ‖scalar p a‖ = 0 := by rw [h, norm_zero]
  rw [norm_C, norm_eq_zero] at h1
  exact ha h1

private theorem p_pos_real : (0 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).pos

private theorem one_lt_p_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

theorem p_ne_zero_padic : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

/-- The uniformizer `p` as a unit of `ℚ_[p]`. -/
@[expose] def pUnit : ℚ_[p]ˣ := Units.mk0 (p : ℚ_[p]) (p_ne_zero_padic p)

@[simp]
theorem pUnit_val : (pUnit p : ℚ_[p]) = (p : ℚ_[p]) := rfl

private theorem norm_p_padic : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ :=
  Padic.norm_p

private theorem norm_p_zpow (m : ℤ) : ‖(p : ℚ_[p]) ^ m‖ = (p : ℝ) ^ (-m) := by
  rw [norm_zpow, norm_p_padic, inv_zpow', zpow_neg]

private theorem gaussNorm_eq_zpow_or_zero (q : MvPolynomial Unit ℚ_[p]) :
    q = 0 ∨ ∃ m : ℤ, gaussNorm q = (p : ℝ) ^ (-m) := by
  classical
  by_cases hq : q = 0
  · exact Or.inl hq
  · right
    have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr hq
    obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image q.support (fun d => ‖q.coeff d‖) hne
    have hcoeff_ne : q.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
    have hgn : gaussNorm q = ‖q.coeff d₀‖ := by
      apply le_antisymm
      · unfold gaussNorm MvPowerSeries.gaussNorm
        apply Real.iSup_le _ (norm_nonneg _)
        intro d
        simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.coeff_coe]
        by_cases hd : d ∈ q.support
        · exact hmax d hd
        · rw [MvPolynomial.notMem_support_iff.mp hd, norm_zero]
          exact norm_nonneg _
      · exact norm_coeff_le q d₀
    refine ⟨(q.coeff d₀).valuation, ?_⟩
    rw [hgn, Padic.norm_eq_zpow_neg_valuation hcoeff_ne]

/-- Every nonzero element of `ℚ_p⟨T⟩` has Gauss norm of the form `p ^ (-m)` for an integer `m`. -/
theorem norm_eq_zpow_or_zero (f : TateDisk p) :
    f = 0 ∨ ∃ m : ℤ, ‖f‖ = (p : ℝ) ^ (-m) := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · right
    have hpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    obtain ⟨q, hq⟩ := Metric.mem_closure_range_iff.mp
      ((denseRange_polynomialMap ℚ_[p] Unit) f) ‖f‖ hpos
    have hdist : ‖f - polynomialMap ℚ_[p] Unit q‖ < ‖f‖ := by
      simpa only [dist_eq_norm] using hq
    have heq : ‖polynomialMap ℚ_[p] Unit q‖ = ‖f‖ := by
      have h2 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := f)
        (y := -(f - polynomialMap ℚ_[p] Unit q)) (by
          rw [norm_neg]
          exact ne_of_gt hdist)
      have h3 : f + -(f - polynomialMap ℚ_[p] Unit q) = polynomialMap ℚ_[p] Unit q := by ring
      rw [h3, norm_neg, max_eq_left hdist.le] at h2
      exact h2
    rw [norm_polynomialMap] at heq
    rcases gaussNorm_eq_zpow_or_zero p q with rfl | ⟨m, hm⟩
    · rw [gaussNorm_zero] at heq
      exact absurd heq.symm hpos.ne'
    · exact ⟨m, heq.symm.trans hm⟩

/-- The integer Gauss valuation `m(f)` of a nonzero element `f ∈ ℚ_p⟨T⟩` (and `0` at `0`). -/
def gaussInt (f : TateDisk p) : ℤ :=
  @dite _ (f = 0) (Classical.propDecidable _) (fun _ => 0)
    (fun hf => Classical.choose ((norm_eq_zpow_or_zero p f).resolve_left hf))

theorem norm_eq_zpow_neg_gaussInt {f : TateDisk p} (hf : f ≠ 0) :
    ‖f‖ = (p : ℝ) ^ (-gaussInt p f) := by
  unfold gaussInt
  rw [dite_eq_right hf]
  exact Classical.choose_spec ((norm_eq_zpow_or_zero p f).resolve_left hf)

theorem gaussInt_unique {f : TateDisk p} {m : ℤ} (h : ‖f‖ = (p : ℝ) ^ (-m)) :
    gaussInt p f = m := by
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at h
    exact (zpow_pos (p_pos_real p) (-m)).ne h
  have h1 := norm_eq_zpow_neg_gaussInt p hf
  rw [h] at h1
  have hinj := (zpow_right_strictMono₀ (one_lt_p_real p)).injective h1
  omega

theorem gaussInt_scalar {a : ℚ_[p]} (ha : a ≠ 0) :
    gaussInt p (scalar p a) = a.valuation := by
  apply gaussInt_unique
  rw [norm_C, Padic.norm_eq_zpow_neg_valuation ha]

theorem gaussInt_one : gaussInt p 1 = 0 := by
  apply gaussInt_unique
  rw [norm_one_tateDisk]
  simp

theorem gaussInt_coord : gaussInt p (coord p) = 0 := by
  apply gaussInt_unique
  rw [norm_coord]
  simp

theorem gaussInt_p_zpow_mul {f : TateDisk p} (hf : f ≠ 0) (k : ℤ) :
    ‖scalar p ((p : ℚ_[p]) ^ k) * f‖ = (p : ℝ) ^ (-(k + gaussInt p f)) := by
  have hle : ‖scalar p ((p : ℚ_[p]) ^ k) * f‖ ≤ (p : ℝ) ^ (-k) * ‖f‖ := by
    simpa only [norm_C, norm_p_zpow] using norm_mul_le (scalar p ((p : ℚ_[p]) ^ k)) f
  have hge : (p : ℝ) ^ (-k) * ‖f‖ ≤ ‖scalar p ((p : ℚ_[p]) ^ k) * f‖ := by
    have hinv : f = scalar p ((p : ℚ_[p]) ^ (-k)) * (scalar p ((p : ℚ_[p]) ^ k) * f) := by
      rw [← mul_assoc, ← map_mul, ← zpow_add₀ (p_ne_zero_padic p), neg_add_cancel, zpow_zero,
        map_one, one_mul]
    have h1 := norm_mul_le (scalar p ((p : ℚ_[p]) ^ (-k))) (scalar p ((p : ℚ_[p]) ^ k) * f)
    rw [← hinv, norm_C, norm_p_zpow, neg_neg] at h1
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-k) := zpow_pos (p_pos_real p) (-k)
    have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [← mul_assoc, ← zpow_add₀ (p_pos_real p).ne', neg_add_cancel, zpow_zero, one_mul] at hmul
    exact hmul
  rw [le_antisymm hle hge, norm_eq_zpow_neg_gaussInt p hf, ← zpow_add₀ (p_pos_real p).ne']
  congr 1
  ring

/-! #### Reduction modulo `{‖f‖ < 1}` to `𝔽_p[T]` -/

private def mkPadicInt {a : ℚ_[p]} (h : ‖a‖ ≤ 1) : ℤ_[p] :=
  ⟨a, h⟩

private def padicToZMod (a : ℚ_[p]) : ZMod p :=
  @dite _ (‖a‖ ≤ 1) (Classical.propDecidable _) (fun h => PadicInt.toZMod (mkPadicInt p h))
    (fun _ => 0)

private theorem padicToZMod_of_le_one {a : ℚ_[p]} (h : ‖a‖ ≤ 1) :
    padicToZMod p a = PadicInt.toZMod (mkPadicInt p h) :=
  dite_eq_left h

private theorem padicToZMod_zero : padicToZMod p 0 = 0 := by
  rw [padicToZMod_of_le_one p (by simp)]
  exact map_zero _

private theorem padicToZMod_eq_zero_iff {a : ℚ_[p]} (h : ‖a‖ ≤ 1) :
    padicToZMod p a = 0 ↔ ‖a‖ < 1 := by
  rw [padicToZMod_of_le_one p h, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
  change ¬ ‖a‖ = 1 ↔ ‖a‖ < 1
  exact ⟨fun hne => lt_of_le_of_ne h hne, fun hlt => ne_of_lt hlt⟩

private theorem padicToZMod_add {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    padicToZMod p (a + b) = padicToZMod p a + padicToZMod p b := by
  have hab : ‖a + b‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  rw [padicToZMod_of_le_one p hab, padicToZMod_of_le_one p ha, padicToZMod_of_le_one p hb]
  exact map_add PadicInt.toZMod (mkPadicInt p ha) (mkPadicInt p hb)

private theorem padicToZMod_mul {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    padicToZMod p (a * b) = padicToZMod p a * padicToZMod p b := by
  have hab : ‖a * b‖ ≤ 1 := (norm_mul_le a b).trans (real_mul_le_one ha (norm_nonneg b) hb)
  rw [padicToZMod_of_le_one p hab, padicToZMod_of_le_one p ha, padicToZMod_of_le_one p hb]
  exact map_mul PadicInt.toZMod (mkPadicInt p ha) (mkPadicInt p hb)

private def polyReduce (q : MvPolynomial Unit ℚ_[p]) : Polynomial (ZMod p) :=
  ∑ d ∈ q.support, Polynomial.monomial (d ()) (padicToZMod p (q.coeff d))

private theorem unit_finsupp_eq_single (d : Unit →₀ ℕ) : d = Finsupp.single () (d ()) := by
  ext
  simp

private theorem coeff_polyReduce (q : MvPolynomial Unit ℚ_[p]) (n : ℕ) :
    (polyReduce p q).coeff n = padicToZMod p (q.coeff (Finsupp.single () n)) := by
  classical
  unfold polyReduce
  change (Polynomial.lcoeff (ZMod p) n)
      (∑ d ∈ q.support, Polynomial.monomial (d ()) (padicToZMod p (q.coeff d))) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  have huniq : ∀ d : Unit →₀ ℕ, d () = n ↔ d = Finsupp.single () n := by
    intro d
    constructor
    · intro h
      rw [unit_finsupp_eq_single d, h]
    · rintro rfl
      simp
  by_cases hmem : Finsupp.single () n ∈ q.support
  · rw [Finset.sum_eq_single (Finsupp.single () n)]
    · simp
    · intro d _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne ((huniq d).mp h.symm))
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hmem, padicToZMod_zero]
    · intro d hd
      exact Finsupp.single_eq_of_ne (fun h => hmem ((huniq d).mp h.symm ▸ hd))

private theorem polyReduce_eq_zero_iff {q : MvPolynomial Unit ℚ_[p]} (hq : gaussNorm q ≤ 1) :
    polyReduce p q = 0 ↔ gaussNorm q < 1 := by
  classical
  constructor
  · intro h0
    have hcoeff : ∀ d : Unit →₀ ℕ, ‖q.coeff d‖ < 1 := by
      intro d
      have hc : (polyReduce p q).coeff (d ()) = 0 := by rw [h0]; simp
      rw [coeff_polyReduce, ← unit_finsupp_eq_single d] at hc
      exact (padicToZMod_eq_zero_iff p ((norm_coeff_le q d).trans hq)).mp hc
    rcases gaussNorm_eq_zpow_or_zero p q with rfl | ⟨m, hm⟩
    · rw [gaussNorm_zero]; norm_num
    · have hne : q.support.Nonempty := MvPolynomial.support_nonempty.mpr (by
        intro hq0; rw [hq0, gaussNorm_zero] at hm; exact (zpow_pos (p_pos_real p) (-m)).ne hm)
      obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image q.support (fun d => ‖q.coeff d‖) hne
      have hgn : gaussNorm q ≤ ‖q.coeff d₀‖ := by
        unfold gaussNorm MvPowerSeries.gaussNorm
        apply Real.iSup_le _ (norm_nonneg _)
        intro d
        simp only [Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, MvPolynomial.coeff_coe]
        by_cases hd : d ∈ q.support
        · exact hmax d hd
        · rw [MvPolynomial.notMem_support_iff.mp hd, norm_zero]
          exact norm_nonneg _
      exact lt_of_le_of_lt hgn (hcoeff d₀)
  · intro hlt
    ext n
    rw [coeff_polyReduce, Polynomial.coeff_zero]
    exact (padicToZMod_eq_zero_iff p ((norm_coeff_le q _).trans hlt.le)).mpr
      (lt_of_le_of_lt (norm_coeff_le q _) hlt)

private theorem polyReduce_one : polyReduce p 1 = 1 := by
  ext n
  rw [coeff_polyReduce, Polynomial.coeff_one]
  by_cases hn : n = 0
  · subst hn
    simp only [Finsupp.single_zero, MvPolynomial.coeff_one, ↓reduceIte]
    rw [padicToZMod_of_le_one p (by simp)]
    exact map_one _
  · have hne : (0 : Unit →₀ ℕ) ≠ Finsupp.single () n := by
      intro h
      have := congrArg (fun f : Unit →₀ ℕ => f ()) h
      simp at this
      exact hn this.symm
    rw [ite_eq_right hn, MvPolynomial.coeff_one, ite_eq_right hne, padicToZMod_zero]

private theorem polyReduce_add {q₁ q₂ : MvPolynomial Unit ℚ_[p]}
    (h₁ : gaussNorm q₁ ≤ 1) (h₂ : gaussNorm q₂ ≤ 1) :
    polyReduce p (q₁ + q₂) = polyReduce p q₁ + polyReduce p q₂ := by
  ext n
  rw [Polynomial.coeff_add, coeff_polyReduce, coeff_polyReduce, coeff_polyReduce]
  have hadd : (q₁ + q₂).coeff (Finsupp.single () n) =
      q₁.coeff (Finsupp.single () n) + q₂.coeff (Finsupp.single () n) := by
    simp
  rw [hadd]
  exact padicToZMod_add p ((norm_coeff_le q₁ _).trans h₁) ((norm_coeff_le q₂ _).trans h₂)

private theorem polyReduce_mul {q₁ q₂ : MvPolynomial Unit ℚ_[p]}
    (h₁ : gaussNorm q₁ ≤ 1) (h₂ : gaussNorm q₂ ≤ 1) :
    polyReduce p (q₁ * q₂) = polyReduce p q₁ * polyReduce p q₂ := by
  classical
  ext n
  rw [coeff_polyReduce, MvPolynomial.coeff_mul, Polynomial.coeff_mul]
  have hsum : ∑ x ∈ Finset.antidiagonal (Finsupp.single () n),
      q₁.coeff x.1 * q₂.coeff x.2 =
      ∑ x ∈ Finset.antidiagonal n,
        q₁.coeff (Finsupp.single () x.1) * q₂.coeff (Finsupp.single () x.2) := by
    refine Finset.sum_bij (fun x _ => (x.1 (), x.2 ())) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_antidiagonal] at hx ⊢
      have := congrArg (fun f : Unit →₀ ℕ => f ()) hx
      simpa using this
    · intro x₁ _ x₂ _ heq
      rcases x₁ with ⟨a₁, b₁⟩
      rcases x₂ with ⟨a₂, b₂⟩
      simp only [Prod.mk.injEq] at heq
      apply Prod.ext
      · rw [unit_finsupp_eq_single a₁, unit_finsupp_eq_single a₂, heq.1]
      · rw [unit_finsupp_eq_single b₁, unit_finsupp_eq_single b₂, heq.2]
    · intro y hy
      rw [Finset.mem_antidiagonal] at hy
      refine ⟨(Finsupp.single () y.1, Finsupp.single () y.2), ?_, by simp⟩
      rw [Finset.mem_antidiagonal]
      ext
      simpa using hy
    · intro x _
      rw [← unit_finsupp_eq_single x.1, ← unit_finsupp_eq_single x.2]
  rw [hsum]
  have hterm : ∀ x ∈ Finset.antidiagonal n,
      ‖q₁.coeff (Finsupp.single () x.1) * q₂.coeff (Finsupp.single () x.2)‖ ≤ 1 := by
    intro x _
    exact (norm_mul_le _ _).trans
      (real_mul_le_one ((norm_coeff_le q₁ _).trans h₁) (norm_nonneg _)
        ((norm_coeff_le q₂ _).trans h₂))
  have hpadic_sum : ∀ (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℚ_[p]),
      (∀ x ∈ s, ‖f x‖ ≤ 1) →
      padicToZMod p (∑ x ∈ s, f x) = ∑ x ∈ s, padicToZMod p (f x) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simp [padicToZMod_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hsum_le : ‖∑ x ∈ s, f x‖ ≤ 1 := by
        have hfs : ∀ x ∈ s, ‖f x‖ ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
        clear ih ha hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert b t hb iht =>
          rw [Finset.sum_insert hb]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans
            (max_le (hfs b (Finset.mem_insert_self _ _))
              (iht (fun x hx => hfs x (Finset.mem_insert_of_mem hx))))
      rw [padicToZMod_add p (hf a (Finset.mem_insert_self _ _)) hsum_le,
        ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]
  rw [hpadic_sum _ _ hterm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [padicToZMod_mul p ((norm_coeff_le q₁ _).trans h₁) ((norm_coeff_le q₂ _).trans h₂),
    coeff_polyReduce, coeff_polyReduce]

private theorem exists_approx_lt_one (f : powerBoundedSubring p) :
    ∃ q : MvPolynomial Unit ℚ_[p],
      gaussNorm q ≤ 1 ∧ ‖(f : TateDisk p) - polynomialMap ℚ_[p] Unit q‖ < 1 := by
  obtain ⟨q, hq⟩ := Metric.mem_closure_range_iff.mp
    ((denseRange_polynomialMap ℚ_[p] Unit) (f : TateDisk p)) 1 zero_lt_one
  have hdist : ‖(f : TateDisk p) - polynomialMap ℚ_[p] Unit q‖ < 1 := by
    simpa only [dist_eq_norm] using hq
  have hgn : gaussNorm q ≤ 1 := by
    rw [← norm_polynomialMap]
    have hsub : polynomialMap ℚ_[p] Unit q =
        (f : TateDisk p) - ((f : TateDisk p) - polynomialMap ℚ_[p] Unit q) := by ring
    rw [hsub]
    exact (norm_sub_le_max_ultra _ _).trans (max_le f.property hdist.le)
  exact ⟨q, hgn, hdist⟩

private theorem polyReduce_eq_of_approx {f : powerBoundedSubring p}
    {q₁ q₂ : MvPolynomial Unit ℚ_[p]}
    (_h₁ : gaussNorm q₁ ≤ 1) (hd₁ : ‖(f : TateDisk p) - polynomialMap ℚ_[p] Unit q₁‖ < 1)
    (h₂ : gaussNorm q₂ ≤ 1) (hd₂ : ‖(f : TateDisk p) - polynomialMap ℚ_[p] Unit q₂‖ < 1) :
    polyReduce p q₁ = polyReduce p q₂ := by
  have hdiff_lt : gaussNorm (q₁ - q₂) < 1 := by
    rw [← norm_polynomialMap, map_sub]
    have hrew : polynomialMap ℚ_[p] Unit q₁ - polynomialMap ℚ_[p] Unit q₂ =
        ((f : TateDisk p) - polynomialMap ℚ_[p] Unit q₂) -
        ((f : TateDisk p) - polynomialMap ℚ_[p] Unit q₁) := by ring
    rw [hrew]
    exact (norm_sub_le_max_ultra _ _).trans_lt (max_lt hd₂ hd₁)
  have hzero : polyReduce p (q₁ - q₂) = 0 :=
    (polyReduce_eq_zero_iff p hdiff_lt.le).mpr hdiff_lt
  have hadd := polyReduce_add p hdiff_lt.le h₂
  rw [sub_add_cancel, hzero, zero_add] at hadd
  exact hadd

/-- Reduction homomorphism `A° →+* 𝔽_p[T]` modulo `{f ∈ A° | ‖f‖ < 1}`. -/
def reduce : powerBoundedSubring p →+* Polynomial (ZMod p) where
  toFun f := polyReduce p (Classical.choose (exists_approx_lt_one p f))
  map_one' := by
    have hspec := Classical.choose_spec (exists_approx_lt_one p 1)
    have h1 : gaussNorm (1 : MvPolynomial Unit ℚ_[p]) ≤ 1 := by
      rw [← norm_polynomialMap, map_one, norm_one_tateDisk]
    have hd1 : ‖((1 : powerBoundedSubring p) : TateDisk p) - polynomialMap ℚ_[p] Unit 1‖ < 1 := by
      simp
    rw [polyReduce_eq_of_approx p hspec.1 hspec.2 h1 hd1, polyReduce_one]
  map_zero' := by
    have hspec := Classical.choose_spec (exists_approx_lt_one p 0)
    have h0 : gaussNorm (0 : MvPolynomial Unit ℚ_[p]) ≤ 1 := by rw [gaussNorm_zero]; norm_num
    have hd0 : ‖((0 : powerBoundedSubring p) : TateDisk p) - polynomialMap ℚ_[p] Unit 0‖ < 1 := by
      simp
    rw [polyReduce_eq_of_approx p hspec.1 hspec.2 h0 hd0]
    exact (polyReduce_eq_zero_iff p h0).mpr (by rw [gaussNorm_zero]; norm_num)
  map_add' f g := by
    have hfg := Classical.choose_spec (exists_approx_lt_one p (f + g))
    have hf := Classical.choose_spec (exists_approx_lt_one p f)
    have hg := Classical.choose_spec (exists_approx_lt_one p g)
    let qf := Classical.choose (exists_approx_lt_one p f)
    let qg := Classical.choose (exists_approx_lt_one p g)
    have hadd_le : gaussNorm (qf + qg) ≤ 1 :=
      (gaussNorm_add_le_max qf qg).trans (max_le hf.1 hg.1)
    have hadd_dist : ‖((f + g : powerBoundedSubring p) : TateDisk p) -
        polynomialMap ℚ_[p] Unit (qf + qg)‖ < 1 := by
      rw [Subring.coe_add, map_add]
      have hrew : (f : TateDisk p) + g - (polynomialMap ℚ_[p] Unit qf + polynomialMap ℚ_[p] Unit qg) =
          ((f : TateDisk p) - polynomialMap ℚ_[p] Unit qf) +
          ((g : TateDisk p) - polynomialMap ℚ_[p] Unit qg) := by ring
      rw [hrew]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hf.2 hg.2)
    rw [polyReduce_eq_of_approx p hfg.1 hfg.2 hadd_le hadd_dist, polyReduce_add p hf.1 hg.1]
  map_mul' f g := by
    have hfg := Classical.choose_spec (exists_approx_lt_one p (f * g))
    have hf := Classical.choose_spec (exists_approx_lt_one p f)
    have hg := Classical.choose_spec (exists_approx_lt_one p g)
    let qf := Classical.choose (exists_approx_lt_one p f)
    let qg := Classical.choose (exists_approx_lt_one p g)
    have hmul_le : gaussNorm (qf * qg) ≤ 1 :=
      (gaussNorm_mul_le qf qg).trans (real_mul_le_one hf.1 (gaussNorm_nonneg qg) hg.1)
    have hmul_dist : ‖((f * g : powerBoundedSubring p) : TateDisk p) -
        polynomialMap ℚ_[p] Unit (qf * qg)‖ < 1 := by
      rw [Subring.coe_mul, map_mul]
      have hrew : (f : TateDisk p) * g - polynomialMap ℚ_[p] Unit qf * polynomialMap ℚ_[p] Unit qg =
          ((f : TateDisk p) - polynomialMap ℚ_[p] Unit qf) * g +
          polynomialMap ℚ_[p] Unit qf * ((g : TateDisk p) - polynomialMap ℚ_[p] Unit qg) := by ring
      rw [hrew]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · exact (norm_mul_le _ _).trans_lt
          (lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) g.property) hf.2)
      · have hqf : ‖polynomialMap ℚ_[p] Unit qf‖ ≤ 1 := by rw [norm_polynomialMap]; exact hf.1
        exact (norm_mul_le _ _).trans_lt
          (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hqf) hg.2)
    rw [polyReduce_eq_of_approx p hfg.1 hfg.2 hmul_le hmul_dist, polyReduce_mul p hf.1 hg.1]

private theorem reduce_eq_polyReduce {f : powerBoundedSubring p} {q : MvPolynomial Unit ℚ_[p]}
    (hq : gaussNorm q ≤ 1) (hd : ‖(f : TateDisk p) - polynomialMap ℚ_[p] Unit q‖ < 1) :
    reduce p f = polyReduce p q := by
  have hspec := Classical.choose_spec (exists_approx_lt_one p f)
  exact polyReduce_eq_of_approx p hspec.1 hspec.2 hq hd

theorem reduce_eq_zero_iff (f : powerBoundedSubring p) :
    reduce p f = 0 ↔ ‖(f : TateDisk p)‖ < 1 := by
  have hspec := Classical.choose_spec (exists_approx_lt_one p f)
  let q := Classical.choose (exists_approx_lt_one p f)
  change polyReduce p q = 0 ↔ ‖(f : TateDisk p)‖ < 1
  rw [polyReduce_eq_zero_iff p hspec.1]
  constructor
  · intro hlt
    have hrew : (f : TateDisk p) =
        polynomialMap ℚ_[p] Unit q + ((f : TateDisk p) - polynomialMap ℚ_[p] Unit q) := by ring
    rw [hrew]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hspec.2)
    rwa [norm_polynomialMap]
  · intro hlt
    rw [← norm_polynomialMap]
    have hrew : polynomialMap ℚ_[p] Unit q =
        (f : TateDisk p) - ((f : TateDisk p) - polynomialMap ℚ_[p] Unit q) := by ring
    rw [hrew]
    exact (norm_sub_le_max_ultra _ _).trans_lt (max_lt hlt hspec.2)

theorem reduce_coord :
    reduce p ⟨coord p, coord_mem_powerBoundedSubring p⟩ = Polynomial.X := by
  have hq : gaussNorm (MvPolynomial.X () : MvPolynomial Unit ℚ_[p]) ≤ 1 := by
    rw [← norm_polynomialMap, polynomialMap_X, norm_coord]
  have hd : ‖coord p - polynomialMap ℚ_[p] Unit (MvPolynomial.X ())‖ < 1 := by
    rw [polynomialMap_X, sub_self, norm_zero]; norm_num
  rw [reduce_eq_polyReduce p hq hd]
  ext n
  rw [coeff_polyReduce, Polynomial.coeff_X]
  by_cases hn : n = 1
  · subst hn
    have h1 : (MvPolynomial.X () : MvPolynomial Unit ℚ_[p]).coeff (Finsupp.single () 1) = 1 := by
      simp [MvPolynomial.coeff_X]
    rw [ite_eq_left rfl, h1, padicToZMod_of_le_one p (by simp)]
    exact map_one _
  · have h0 : (MvPolynomial.X () : MvPolynomial Unit ℚ_[p]).coeff (Finsupp.single () n) = 0 := by
      rw [MvPolynomial.coeff_X]
      exact ite_eq_right (fun h => hn (by
        have := congrArg (fun f : Unit →₀ ℕ => f ()) h
        simpa using this.symm))
    rw [ite_eq_right (Ne.symm hn), h0, padicToZMod_zero]

theorem reduce_scalar (a : ℤ_[p]) :
    reduce p ⟨scalar p (a : ℚ_[p]), by rw [mem_powerBoundedSubring, norm_C]; exact a.property⟩ =
      Polynomial.C (PadicInt.toZMod a) := by
  have hq : gaussNorm (MvPolynomial.C (a : ℚ_[p]) : MvPolynomial Unit ℚ_[p]) ≤ 1 := by
    rw [← norm_polynomialMap, polynomialMap_C, norm_C]; exact a.property
  have hd : ‖scalar p (a : ℚ_[p]) - polynomialMap ℚ_[p] Unit (MvPolynomial.C (a : ℚ_[p]))‖ < 1 := by
    rw [polynomialMap_C, sub_self, norm_zero]; norm_num
  rw [reduce_eq_polyReduce p hq hd]
  ext n
  rw [coeff_polyReduce, Polynomial.coeff_C]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, Finsupp.single_zero, MvPolynomial.coeff_C, ite_eq_left rfl,
      padicToZMod_of_le_one p a.property]
    rfl
  · have hne : Finsupp.single () n ≠ 0 := by
      intro h
      have := congrArg (fun f : Unit →₀ ℕ => f ()) h
      simp [hn] at this
    rw [ite_eq_right hn, MvPolynomial.coeff_C, ite_eq_right hne.symm, padicToZMod_zero]

/-- Explicit polynomial lift of any `P ∈ 𝔽_p[T]` into `A°` with `reduce p (liftPoly p P) = P`. -/
def liftPoly (P : Polynomial (ZMod p)) : powerBoundedSubring p :=
  ⟨polynomialMap ℚ_[p] Unit
      (∑ i ∈ P.support, MvPolynomial.monomial (Finsupp.single () i) ((P.coeff i).val : ℚ_[p])),
    by
      rw [mem_powerBoundedSubring, norm_polynomialMap]
      have hsum : ∀ s : Finset ℕ,
          gaussNorm (∑ i ∈ s,
            MvPolynomial.monomial (Finsupp.single () i) ((P.coeff i).val : ℚ_[p])) ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [gaussNorm_zero]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine (gaussNorm_add_le_max _ _).trans (max_le ?_ ih)
          rw [gaussNorm_monomial]
          exact padic_norm_natCast_le_one p _
      exact hsum P.support⟩

theorem reduce_liftPoly (P : Polynomial (ZMod p)) : reduce p (liftPoly p P) = P := by
  classical
  let q : MvPolynomial Unit ℚ_[p] :=
    ∑ i ∈ P.support, MvPolynomial.monomial (Finsupp.single () i) ((P.coeff i).val : ℚ_[p])
  have hq : gaussNorm q ≤ 1 := by
    have h := (liftPoly p P).property
    rw [mem_powerBoundedSubring] at h
    simpa only [liftPoly, norm_polynomialMap] using h
  have hd : ‖((liftPoly p P : powerBoundedSubring p) : TateDisk p) -
      polynomialMap ℚ_[p] Unit q‖ < 1 := by
    change ‖polynomialMap ℚ_[p] Unit q - polynomialMap ℚ_[p] Unit q‖ < 1
    rw [sub_self, norm_zero]; norm_num
  rw [reduce_eq_polyReduce p hq hd]
  ext n
  rw [coeff_polyReduce]
  have hcoeff : q.coeff (Finsupp.single () n) = ((P.coeff n).val : ℚ_[p]) := by
    dsimp only [q]
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro i _ hne
        exact ite_eq_right (fun h => hne (by
          have := congrArg (fun f : Unit →₀ ℕ => f ()) h
          simpa using this))
      · intro h; exact absurd hn h
    · rw [Finset.sum_eq_zero]
      · rw [Polynomial.notMem_support_iff.mp hn]
        simp
      · intro i hi
        exact ite_eq_right (fun h => hn (by
          have := congrArg (fun f : Unit →₀ ℕ => f ()) h
          simp at this
          exact this ▸ hi))
  rw [hcoeff, padicToZMod_of_le_one p (padic_norm_natCast_le_one p _)]
  have hnat : mkPadicInt p (padic_norm_natCast_le_one p (P.coeff n).val) =
      ((P.coeff n).val : ℤ_[p]) := by
    apply Subtype.ext
    change ((P.coeff n).val : ℚ_[p]) = (((P.coeff n).val : ℤ_[p]) : ℚ_[p])
    exact (map_natCast (PadicInt.Coe.ringHom (p := p)) (P.coeff n).val).symm
  rw [hnat, map_natCast, ZMod.natCast_zmod_val]

theorem reduce_surjective : Function.Surjective (reduce p) :=
  fun P => ⟨liftPoly p P, reduce_liftPoly p P⟩

/-! #### Multiplicativity of the Gauss norm, integral domain structure, and `resPoly` -/

/-- Normalize a nonzero element `f ∈ ℚ_p⟨T⟩` into the unit sphere `{‖g‖ = 1} ⊆ A°`. -/
def normalize {f : TateDisk p} (hf : f ≠ 0) : powerBoundedSubring p :=
  ⟨scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f, by
    rw [mem_powerBoundedSubring, gaussInt_p_zpow_mul p hf (-gaussInt p f)]
    simp⟩

theorem norm_normalize {f : TateDisk p} (hf : f ≠ 0) :
    ‖(normalize p hf : TateDisk p)‖ = 1 := by
  change ‖scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f‖ = 1
  rw [gaussInt_p_zpow_mul p hf (-gaussInt p f)]
  simp

/-- The nonzero reduced residue polynomial `P_f = reduce(p ^ (-m(f)) * f) ∈ 𝔽_p[T] \ {0}`. -/
def resPoly {f : TateDisk p} (hf : f ≠ 0) : Polynomial (ZMod p) :=
  reduce p (normalize p hf)

theorem resPoly_ne_zero {f : TateDisk p} (hf : f ≠ 0) : resPoly p hf ≠ 0 := by
  intro h
  have hlt := (reduce_eq_zero_iff p (normalize p hf)).mp h
  rw [norm_normalize p hf] at hlt
  exact lt_irrefl _ hlt

/-- The Gauss norm on `ℚ_p⟨T⟩` is multiplicative. -/
theorem norm_mul_eq (f g : TateDisk p) : ‖f * g‖ = ‖f‖ * ‖g‖ := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  have hprod_ne : reduce p (normalize p hf * normalize p hg) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (resPoly_ne_zero p hf) (resPoly_ne_zero p hg)
  have hnot_lt : ¬ ‖((normalize p hf * normalize p hg : powerBoundedSubring p) : TateDisk p)‖ < 1 :=
    fun h => hprod_ne ((reduce_eq_zero_iff p _).mpr h)
  have hnorm_one : ‖(normalize p hf : TateDisk p) * (normalize p hg : TateDisk p)‖ = 1 :=
    le_antisymm (normalize p hf * normalize p hg).property (not_lt.mp hnot_lt)
  have hrew : (normalize p hf : TateDisk p) * (normalize p hg : TateDisk p) =
      scalar p ((p : ℚ_[p]) ^ (-(gaussInt p f + gaussInt p g))) * (f * g) := by
    change (scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f) *
      (scalar p ((p : ℚ_[p]) ^ (-gaussInt p g)) * g) = _
    rw [neg_add, zpow_add₀ (p_ne_zero_padic p), map_mul]
    ring
  rw [hrew] at hnorm_one
  have hfg_ne : f * g ≠ 0 := by
    intro h0
    rw [h0, mul_zero, norm_zero] at hnorm_one
    norm_num at hnorm_one
  rw [gaussInt_p_zpow_mul p hfg_ne (-(gaussInt p f + gaussInt p g))] at hnorm_one
  have hval : gaussInt p (f * g) = gaussInt p f + gaussInt p g := by
    have h1 : (p : ℝ) ^ (-(-(gaussInt p f + gaussInt p g) + gaussInt p (f * g))) =
        (p : ℝ) ^ (0 : ℤ) := by
      simpa using hnorm_one
    have hinj := (zpow_right_strictMono₀ (one_lt_p_real p)).injective h1
    omega
  rw [norm_eq_zpow_neg_gaussInt p hfg_ne, norm_eq_zpow_neg_gaussInt p hf,
    norm_eq_zpow_neg_gaussInt p hg, hval, neg_add, zpow_add₀ (p_pos_real p).ne']

/-- `ℚ_p⟨T⟩` is an integral domain. -/
instance : IsDomain (TateDisk p) := by
  have : Nontrivial (TateDisk p) := ⟨⟨coord p, 0, coord_ne_zero p⟩⟩
  have : NoZeroDivisors (TateDisk p) := ⟨by
    intro f g hfg
    have h := norm_mul_eq p f g
    rw [hfg, norm_zero] at h
    rcases mul_eq_zero.mp h.symm with hf | hg
    · exact Or.inl (norm_eq_zero.mp hf)
    · exact Or.inr (norm_eq_zero.mp hg)⟩
  exact NoZeroDivisors.to_isDomain _

theorem gaussInt_mul {f g : TateDisk p} (hf : f ≠ 0) (hg : g ≠ 0) :
    gaussInt p (f * g) = gaussInt p f + gaussInt p g := by
  apply gaussInt_unique
  rw [norm_mul_eq, norm_eq_zpow_neg_gaussInt p hf, norm_eq_zpow_neg_gaussInt p hg,
    ← zpow_add₀ (p_pos_real p).ne', neg_add]

theorem resPoly_mul {f g : TateDisk p} (hf : f ≠ 0) (hg : g ≠ 0) :
    resPoly p (mul_ne_zero hf hg) = resPoly p hf * resPoly p hg := by
  rw [resPoly, resPoly, resPoly, ← map_mul]
  congr 1
  apply Subtype.ext
  change scalar p ((p : ℚ_[p]) ^ (-gaussInt p (f * g))) * (f * g) =
    (scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f) *
      (scalar p ((p : ℚ_[p]) ^ (-gaussInt p g)) * g)
  rw [gaussInt_mul p hf hg, neg_add, zpow_add₀ (p_ne_zero_padic p), map_mul]
  ring

theorem resPoly_one : resPoly p (one_ne_zero : (1 : TateDisk p) ≠ 0) = 1 := by
  have h : normalize p (one_ne_zero : (1 : TateDisk p) ≠ 0) = 1 := by
    apply Subtype.ext
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p 1)) * 1 = 1
    rw [gaussInt_one, neg_zero, zpow_zero, map_one, mul_one]
  rw [resPoly, h, map_one]

theorem resPoly_coord : resPoly p (coord_ne_zero p) = Polynomial.X := by
  have h : normalize p (coord_ne_zero p) = ⟨coord p, coord_mem_powerBoundedSubring p⟩ := by
    apply Subtype.ext
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p (coord p))) * coord p = coord p
    rw [gaussInt_coord, neg_zero, zpow_zero, map_one, one_mul]
  rw [resPoly, h, reduce_coord]

theorem resPoly_scalar {a : ℚ_[p]} (ha : a ≠ 0) :
    ∃ c : (ZMod p)ˣ, resPoly p (scalar_ne_zero p ha) = Polynomial.C (c : ZMod p) := by
  let u : ℚ_[p] := (p : ℚ_[p]) ^ (-a.valuation) * a
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_mul, norm_p_zpow, neg_neg, Padic.norm_eq_zpow_neg_valuation ha,
      ← zpow_add₀ (p_pos_real p).ne', add_neg_cancel, zpow_zero]
  let uInt : ℤ_[p] := mkPadicInt p hu_norm.le
  have hnorm_eq : normalize p (scalar_ne_zero p ha) =
      ⟨scalar p (uInt : ℚ_[p]), by rw [mem_powerBoundedSubring, norm_C]; exact uInt.property⟩ := by
    apply Subtype.ext
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p (scalar p a))) * scalar p a = scalar p u
    rw [gaussInt_scalar p ha, ← map_mul]
  have hz_ne : PadicInt.toZMod uInt ≠ 0 := by
    intro h0
    have hlt := (padicToZMod_eq_zero_iff p hu_norm.le).mp
      (by rw [padicToZMod_of_le_one p hu_norm.le]; exact h0)
    rw [hu_norm] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Units.mk0 (PadicInt.toZMod uInt) hz_ne, ?_⟩
  rw [resPoly, hnorm_eq, reduce_scalar]
  rfl

/-- The closed unit ball `A°` coincides literally with the set of power-bounded elements of
`ℚ_p⟨T⟩`. -/
theorem mem_powerBoundedSubring_iff_powerBounded (f : TateDisk p) :
    f ∈ powerBoundedSubring p ↔ ∃ C : ℝ, ∀ n : ℕ, ‖f ^ n‖ ≤ C := by
  have hpow : ∀ n : ℕ, ‖f ^ n‖ = ‖f‖ ^ n := by
    intro n
    induction n with
    | zero => simp [norm_one_tateDisk]
    | succ n ih => rw [pow_succ, pow_succ, norm_mul_eq, ih]
  constructor
  · intro hf
    refine ⟨1, fun n => ?_⟩
    rw [hpow n]
    exact pow_le_one₀ (norm_nonneg f) hf
  · rintro ⟨C, hC⟩
    by_contra hgt
    rw [mem_powerBoundedSubring, not_le] at hgt
    obtain ⟨n, hn⟩ := exists_nat_gt (max C 0 / (‖f‖ - 1))
    have hsub : 0 < ‖f‖ - 1 := sub_pos.mpr hgt
    have hbern : 1 + (n : ℝ) * (‖f‖ - 1) ≤ ‖f‖ ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ ‖f‖ - 1 by linarith) n
      simpa only [add_sub_cancel] using this
    have h1 : max C 0 < (n : ℝ) * (‖f‖ - 1) := (div_lt_iff₀ hsub).mp hn
    have h2 := hC n
    rw [hpow n] at h2
    linarith [le_max_left C 0]

/-- Local constancy of `gaussInt` and `resPoly` on the open ball `{g | ‖g - f‖ < ‖f‖}` around any
nonzero `f ∈ ℚ_p⟨T⟩`. -/
theorem locally_constant_gauss_resPoly {f g : TateDisk p} (hf : f ≠ 0) (hdist : ‖g - f‖ < ‖f‖) :
    ∃ hg : g ≠ 0, gaussInt p g = gaussInt p f ∧ resPoly p hg = resPoly p hf := by
  have hnorm : ‖g‖ = ‖f‖ := by
    have hrew : g = f + (g - f) := by ring
    rw [hrew, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt hdist),
      max_eq_left hdist.le]
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact hf (norm_eq_zero.mp hnorm.symm)
  have hm : gaussInt p g = gaussInt p f := by
    apply gaussInt_unique
    rw [hnorm, norm_eq_zpow_neg_gaussInt p hf]
  refine ⟨hg, hm, ?_⟩
  have hdiff_lt : ‖((normalize p hg - normalize p hf : powerBoundedSubring p) : TateDisk p)‖ < 1 := by
    change ‖scalar p ((p : ℚ_[p]) ^ (-gaussInt p g)) * g -
      scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f‖ < 1
    rw [hm, ← mul_sub]
    have hle := norm_mul_le (scalar p ((p : ℚ_[p]) ^ (-gaussInt p f))) (g - f)
    rw [norm_C, norm_p_zpow, neg_neg] at hle
    refine lt_of_le_of_lt hle ?_
    calc (p : ℝ) ^ gaussInt p f * ‖g - f‖
        < (p : ℝ) ^ gaussInt p f * ‖f‖ :=
          mul_lt_mul_of_pos_left hdist (zpow_pos (p_pos_real p) _)
      _ = 1 := by
          rw [norm_eq_zpow_neg_gaussInt p hf, ← zpow_add₀ (p_pos_real p).ne', add_neg_cancel,
            zpow_zero]
  have hzero : reduce p (normalize p hg - normalize p hf) = 0 :=
    (reduce_eq_zero_iff p _).mpr hdiff_lt
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem gaussInt_add_of_lt {f g : TateDisk p} (hf : f ≠ 0) (hg : g ≠ 0)
    (hlt : gaussInt p f < gaussInt p g) :
    ∃ hfg : f + g ≠ 0, gaussInt p (f + g) = gaussInt p f ∧ resPoly p hfg = resPoly p hf := by
  have hnorm_lt : ‖(f + g) - f‖ < ‖f‖ := by
    rw [add_sub_cancel_left, norm_eq_zpow_neg_gaussInt p hg, norm_eq_zpow_neg_gaussInt p hf]
    exact zpow_right_strictMono₀ (one_lt_p_real p) (neg_lt_neg hlt)
  exact locally_constant_gauss_resPoly p hf hnorm_lt

theorem gaussInt_add_of_eq {f g : TateDisk p} (hf : f ≠ 0) (hg : g ≠ 0)
    (heq : gaussInt p f = gaussInt p g) :
    (resPoly p hf + resPoly p hg ≠ 0 →
      ∃ hfg : f + g ≠ 0,
        gaussInt p (f + g) = gaussInt p f ∧ resPoly p hfg = resPoly p hf + resPoly p hg) ∧
    (resPoly p hf + resPoly p hg = 0 →
      ∀ _hfg : f + g ≠ 0, gaussInt p f < gaussInt p (f + g)) := by
  have hsum_norm : ((normalize p hf + normalize p hg : powerBoundedSubring p) : TateDisk p) =
      scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * (f + g) := by
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f +
      scalar p ((p : ℚ_[p]) ^ (-gaussInt p g)) * g = _
    rw [heq, mul_add]
  have hred : reduce p (normalize p hf + normalize p hg) = resPoly p hf + resPoly p hg :=
    map_add (reduce p) _ _
  constructor
  · intro hne
    have hnot_lt : ¬ ‖((normalize p hf + normalize p hg : powerBoundedSubring p) : TateDisk p)‖ < 1 :=
      fun h => hne (hred ▸ (reduce_eq_zero_iff p _).mpr h)
    have h1 : ‖scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * (f + g)‖ = 1 := by
      rw [← hsum_norm]
      exact le_antisymm (normalize p hf + normalize p hg).property (not_lt.mp hnot_lt)
    have hfg : f + g ≠ 0 := by
      intro h0
      rw [h0, mul_zero, norm_zero] at h1
      norm_num at h1
    rw [gaussInt_p_zpow_mul p hfg (-gaussInt p f)] at h1
    have hm : gaussInt p (f + g) = gaussInt p f := by
      have h1' : (p : ℝ) ^ (-(-gaussInt p f + gaussInt p (f + g))) = (p : ℝ) ^ (0 : ℤ) := by
        simpa using h1
      have hinj := (zpow_right_strictMono₀ (one_lt_p_real p)).injective h1'
      omega
    refine ⟨hfg, hm, ?_⟩
    rw [← hred, resPoly]
    congr 1
    apply Subtype.ext
    rw [hsum_norm]
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p (f + g))) * (f + g) = _
    rw [hm]
  · intro hzero hfg
    have hlt : ‖((normalize p hf + normalize p hg : powerBoundedSubring p) : TateDisk p)‖ < 1 :=
      (reduce_eq_zero_iff p _).mp (hred.trans hzero)
    rw [hsum_norm, gaussInt_p_zpow_mul p hfg (-gaussInt p f)] at hlt
    have hlt' : (p : ℝ) ^ (-(-gaussInt p f + gaussInt p (f + g))) < (p : ℝ) ^ (0 : ℤ) := by
      simpa using hlt
    have hord := (zpow_lt_zpow_iff_right₀ (one_lt_p_real p)).mp hlt'
    omega

/-- The rank-1 Gauss additive valuation `η : AddValuation (TateDisk p) (WithTop ℤ)`. -/
def gaussAddVal : AddValuation (TateDisk p) (WithTop ℤ) :=
  AddValuation.of
    (fun f => @ite _ (f = 0) (Classical.propDecidable _) ⊤ (WithTop.some (gaussInt p f)))
    (by simp)
    (by
      rw [ite_eq_right one_ne_zero, gaussInt_one]
      rfl)
    (by
      intro f g
      by_cases hf : f = 0
      · subst hf; rw [zero_add]; exact min_le_right _ _
      by_cases hg : g = 0
      · subst hg; rw [add_zero]; exact min_le_left _ _
      by_cases hfg : f + g = 0
      · simp [hfg]
      simp only [ite_eq_right hf, ite_eq_right hg, ite_eq_right hfg]
      have hle := IsUltrametricDist.norm_add_le_max f g
      rw [norm_eq_zpow_neg_gaussInt p hfg, norm_eq_zpow_neg_gaussInt p hf,
        norm_eq_zpow_neg_gaussInt p hg] at hle
      rcases le_max_iff.mp hle with h1 | h2
      · have hm : gaussInt p f ≤ gaussInt p (f + g) := by
          have := (zpow_le_zpow_iff_right₀ (one_lt_p_real p)).mp h1
          omega
        exact min_le_of_left_le (WithTop.coe_le_coe.mpr hm)
      · have hm : gaussInt p g ≤ gaussInt p (f + g) := by
          have := (zpow_le_zpow_iff_right₀ (one_lt_p_real p)).mp h2
          omega
        exact min_le_of_right_le (WithTop.coe_le_coe.mpr hm))
    (by
      intro f g
      by_cases hf : f = 0
      · simp [hf]
      by_cases hg : g = 0
      · simp [hg]
      have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      simp only [ite_eq_right hf, ite_eq_right hg, ite_eq_right hfg]
      change WithTop.some (gaussInt p (f * g)) =
        WithTop.some (gaussInt p f) + WithTop.some (gaussInt p g)
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      exact gaussInt_mul p hf hg)

@[simp]
theorem gaussAddVal_of_ne_zero {f : TateDisk p} (hf : f ≠ 0) :
    gaussAddVal p f = WithTop.some (gaussInt p f) := by
  change (@ite _ (f = 0) (Classical.propDecidable _) ⊤ (WithTop.some (gaussInt p f))) = _
  rw [ite_eq_right hf]

theorem gaussAddVal_top_iff (f : TateDisk p) : gaussAddVal p f = ⊤ ↔ f = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · simp [gaussAddVal_of_ne_zero p hf, hf]

theorem gaussAddVal_le_iff_norm_ge (f g : TateDisk p) :
    gaussAddVal p f ≤ gaussAddVal p g ↔ ‖g‖ ≤ ‖f‖ := by
  by_cases hf : f = 0
  · subst hf
    rw [AddValuation.map_zero, top_le_iff, gaussAddVal_top_iff, norm_zero]
    exact ⟨fun h => by simp [h], fun h => norm_eq_zero.mp (le_antisymm h (norm_nonneg _))⟩
  by_cases hg : g = 0
  · subst hg
    simp [AddValuation.map_zero, norm_nonneg]
  rw [gaussAddVal_of_ne_zero p hf, gaussAddVal_of_ne_zero p hg, WithTop.coe_le_coe,
    norm_eq_zpow_neg_gaussInt p hf, norm_eq_zpow_neg_gaussInt p hg,
    zpow_le_zpow_iff_right₀ (one_lt_p_real p), neg_le_neg_iff]

/-! ### Section 2: General Gauss refinements `v_w(f) = (m(f), w(P_f))` -/

section GeneralRefinement

variable {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]

/-- Every additive valuation on `𝔽_p[T]` into `WithTop H` (with `H` a linearly ordered additive
abelian group) vanishes on nonzero constants `𝔽_pˣ`. -/
theorem residueVal_unit_const (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (c : (ZMod p)ˣ) : w (Polynomial.C (c : ZMod p)) = 0 := by
  have hfin : w (Polynomial.C (c : ZMod p)) ≠ ⊤ := by
    intro htop
    have h1 : w (Polynomial.C (c : ZMod p) * Polynomial.C ((c⁻¹ : (ZMod p)ˣ) : ZMod p)) = 0 := by
      rw [← map_mul, Units.mul_inv, map_one, w.map_one]
    rw [w.map_mul, htop, top_add] at h1
    exact WithTop.top_ne_coe h1
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.mp hfin
  have hcard : 0 < Fintype.card (ZMod p)ˣ := Fintype.card_pos
  have hpow : (Polynomial.C (c : ZMod p)) ^ Fintype.card (ZMod p)ˣ = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
  have h0 : (Fintype.card (ZMod p)ˣ : ℕ) • g = 0 := by
    have h := congrArg w hpow
    rw [w.map_pow, w.map_one, ← hg, ← WithTop.coe_nsmul] at h
    exact WithTop.coe_injective h
  have hg0 : g = 0 := by
    rcases lt_trichotomy g 0 with hlt | rfl | hgt
    · exact absurd h0 (ne_of_lt (nsmul_neg hlt hcard.ne'))
    · rfl
    · exact absurd h0 (ne_of_gt (nsmul_pos hgt hcard.ne'))
  rw [← hg, hg0]
  rfl

private def wFin (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    {P : Polynomial (ZMod p)} (hP : P ≠ 0) : H :=
  WithTop.untop (w P) (by intro h; exact hP ((hsupp P).mp h))

private theorem coe_wFin (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    WithTop.some (wFin p w hsupp hP) = w P :=
  WithTop.coe_untop _ _

/-- The rank-2 Gauss refinement `v_w(f) = (m(f), w(P_f))` in `WithTop (ℤ ×ₗ H)` attached to any
trivial-support additive valuation `w` on `𝔽_p[T]`. -/
def gaussRefinement (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) :
    AddValuation (TateDisk p) (WithTop (ℤ ×ₗ H)) :=
  AddValuation.of
    (fun f => @dite _ (f = 0) (Classical.propDecidable _) (fun _ => ⊤)
      (fun hf => WithTop.some (toLex (gaussInt p f, wFin p w hsupp (resPoly_ne_zero p hf)))))
    (by simp)
    (by
      rw [dite_eq_right one_ne_zero]
      have hw : wFin p w hsupp (resPoly_ne_zero p (one_ne_zero : (1 : TateDisk p) ≠ 0)) = 0 := by
        apply WithTop.coe_injective
        rw [coe_wFin, resPoly_one, w.map_one]
        rfl
      rw [gaussInt_one, hw]
      rfl)
    (by
      intro f g
      by_cases hf : f = 0
      · subst hf; rw [zero_add]; exact min_le_right _ _
      by_cases hg : g = 0
      · subst hg; rw [add_zero]; exact min_le_left _ _
      by_cases hfg : f + g = 0
      · simp [hfg]
      simp only [dite_eq_right hf, dite_eq_right hg, dite_eq_right hfg]
      rcases lt_trichotomy (gaussInt p f) (gaussInt p g) with hlt | heq | hgt
      · obtain ⟨hfg', hm, hres⟩ := gaussInt_add_of_lt p hf hg hlt
        refine min_le_of_left_le (WithTop.coe_le_coe.mpr ?_)
        rw [Prod.Lex.le_iff]
        right
        refine ⟨hm.symm, ?_⟩
        apply WithTop.coe_le_coe.mp
        change WithTop.some (wFin p w hsupp (resPoly_ne_zero p hf)) ≤
          WithTop.some (wFin p w hsupp (resPoly_ne_zero p hfg))
        rw [coe_wFin, coe_wFin, hres]
      · obtain ⟨hcase1, hcase2⟩ := gaussInt_add_of_eq p hf hg heq
        by_cases hsum : resPoly p hf + resPoly p hg = 0
        · have hm : gaussInt p f < gaussInt p (f + g) := hcase2 hsum hfg
          refine min_le_of_left_le (WithTop.coe_le_coe.mpr ?_)
          exact Prod.Lex.le_iff.mpr (Or.inl hm)
        · obtain ⟨_, hm, hres⟩ := hcase1 hsum
          have hmin := w.map_add (resPoly p hf) (resPoly p hg)
          rw [← hres, ← coe_wFin p w hsupp (resPoly_ne_zero p hfg),
            ← coe_wFin p w hsupp (resPoly_ne_zero p hf),
            ← coe_wFin p w hsupp (resPoly_ne_zero p hg)] at hmin
          have hmin' : min (wFin p w hsupp (resPoly_ne_zero p hf))
              (wFin p w hsupp (resPoly_ne_zero p hg)) ≤
              wFin p w hsupp (resPoly_ne_zero p hfg) := by
            rw [← WithTop.coe_le_coe, WithTop.coe_min]
            exact hmin
          rcases min_le_iff.mp hmin' with h1 | h2
          · exact min_le_of_left_le
              (WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inr ⟨hm.symm, h1⟩)))
          · exact min_le_of_right_le
              (WithTop.coe_le_coe.mpr (Prod.Lex.le_iff.mpr (Or.inr ⟨(hm.trans heq).symm, h2⟩)))
      · have hnorm_lt : ‖(f + g) - g‖ < ‖g‖ := by
          rw [add_sub_cancel_right, norm_eq_zpow_neg_gaussInt p hf, norm_eq_zpow_neg_gaussInt p hg]
          exact zpow_right_strictMono₀ (one_lt_p_real p) (neg_lt_neg hgt)
        obtain ⟨hfg', hm, hres⟩ := locally_constant_gauss_resPoly p hg hnorm_lt
        refine min_le_of_right_le (WithTop.coe_le_coe.mpr ?_)
        rw [Prod.Lex.le_iff]
        right
        refine ⟨hm.symm, ?_⟩
        apply WithTop.coe_le_coe.mp
        change WithTop.some (wFin p w hsupp (resPoly_ne_zero p hg)) ≤
          WithTop.some (wFin p w hsupp (resPoly_ne_zero p hfg))
        rw [coe_wFin, coe_wFin, hres])
    (by
      intro f g
      by_cases hf : f = 0
      · simp [hf]
      by_cases hg : g = 0
      · simp [hg]
      have hfg : f * g ≠ 0 := mul_ne_zero hf hg
      simp only [dite_eq_right hf, dite_eq_right hg, dite_eq_right hfg]
      change WithTop.some _ = WithTop.some _ + WithTop.some _
      rw [← WithTop.coe_add, WithTop.coe_eq_coe]
      apply ofLex.injective
      ext
      · exact gaussInt_mul p hf hg
      · apply WithTop.coe_injective
        change WithTop.some (wFin p w hsupp (resPoly_ne_zero p hfg)) =
          WithTop.some (wFin p w hsupp (resPoly_ne_zero p hf) +
            wFin p w hsupp (resPoly_ne_zero p hg))
        rw [WithTop.coe_add, coe_wFin, coe_wFin, coe_wFin, resPoly_mul p hf hg, w.map_mul])

theorem gaussRefinement_of_ne_zero (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    {f : TateDisk p} (hf : f ≠ 0) :
    ∃ hval : H, WithTop.some hval = w (resPoly p hf) ∧
      gaussRefinement p w hsupp f = WithTop.some (toLex (gaussInt p f, hval)) := by
  refine ⟨wFin p w hsupp (resPoly_ne_zero p hf), coe_wFin p w hsupp _, ?_⟩
  change (@dite _ (f = 0) (Classical.propDecidable _) (fun _ => ⊤) _) = _
  rw [dite_eq_right hf]

theorem gaussRefinement_top_iff (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) (f : TateDisk p) :
    gaussRefinement p w hsupp f = ⊤ ↔ f = 0 := by
  by_cases hf : f = 0
  · simp [hf]
  · obtain ⟨hval, _, heq⟩ := gaussRefinement_of_ne_zero p w hsupp hf
    simp [heq, hf]

/-- On scalars `a ∈ ℚ_p \ {0}`, every Gauss refinement restricts to `(v_p(a), 0)`. -/
theorem gaussRefinement_scalar (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    {a : ℚ_[p]} (ha : a ≠ 0) :
    gaussRefinement p w hsupp (scalar p a) = WithTop.some (toLex (a.valuation, (0 : H))) := by
  obtain ⟨hval, hhval, heq⟩ := gaussRefinement_of_ne_zero p w hsupp (scalar_ne_zero p ha)
  rw [heq, gaussInt_scalar p ha]
  congr 1
  apply ofLex.injective
  ext
  · rfl
  · obtain ⟨c, hc⟩ := resPoly_scalar p ha
    rw [hc, residueVal_unit_const p w c] at hhval
    exact WithTop.coe_injective hhval

theorem gaussRefinement_scalar_le_iff (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) (a b : ℚ_[p]) :
    gaussRefinement p w hsupp (scalar p a) ≤ gaussRefinement p w hsupp (scalar p b) ↔
      Padic.addValuation a ≤ Padic.addValuation b := by
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, AddValuation.map_zero, top_le_iff, gaussRefinement_top_iff]
    constructor
    · intro h
      have hb : b = 0 := by
        by_contra hne
        exact scalar_ne_zero p hne h
      simp [hb]
    · intro h
      have hb : b = 0 := Padic.addValuation.top_iff.mp h
      simp [hb]
  by_cases hb : b = 0
  · subst hb
    simp [map_zero, AddValuation.map_zero]
  rw [gaussRefinement_scalar p w hsupp ha, gaussRefinement_scalar p w hsupp hb,
    Padic.addValuation.apply ha, Padic.addValuation.apply hb,
    WithTop.coe_le_coe, WithTop.coe_le_coe, Prod.Lex.le_iff]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact hlt.le
    · exact heq.le
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, le_rfl⟩

theorem gaussRefinement_scalar_norm_le (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) {a b : ℚ_[p]}
    (h : (nnNormHom : ℚ_[p] →*₀ ℝ≥0) a ≤ nnNormHom b) :
    gaussRefinement p w hsupp (scalar p b) ≤ gaussRefinement p w hsupp (scalar p a) := by
  rw [gaussRefinement_scalar_le_iff]
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb
    rw [map_zero, nonpos_iff_eq_zero] at h
    exact absurd ((map_eq_zero _).mp h) ha
  rw [Padic.addValuation.apply ha, Padic.addValuation.apply hb, WithTop.coe_le_coe]
  have hab : ‖a‖ ≤ ‖b‖ := h
  rw [Padic.norm_eq_zpow_neg_valuation ha, Padic.norm_eq_zpow_neg_valuation hb,
    zpow_le_zpow_iff_right₀ (one_lt_p_real p)] at hab
  omega

/-- Every Gauss refinement is locally constant on `ℚ_p⟨T⟩ \ {0}`. -/
theorem gaussRefinement_locally_constant (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    {f g : TateDisk p} (hf : f ≠ 0) (hdist : ‖g - f‖ < ‖f‖) :
    gaussRefinement p w hsupp g = gaussRefinement p w hsupp f := by
  obtain ⟨hg, hm, hres⟩ := locally_constant_gauss_resPoly p hf hdist
  obtain ⟨hval_g, hwg, heqg⟩ := gaussRefinement_of_ne_zero p w hsupp hg
  obtain ⟨hval_f, hwf, heqf⟩ := gaussRefinement_of_ne_zero p w hsupp hf
  rw [heqg, heqf, hm]
  congr 1
  apply ofLex.injective
  ext
  · rfl
  · exact WithTop.coe_injective (hwg.trans (hres ▸ hwf.symm))

/-- Every strict valuation ball `{f | g < v_w(f)}` is open in `ℚ_p⟨T⟩`. -/
theorem gaussRefinement_balls_open (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) (g : ℤ ×ₗ H) :
    IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ H)) < gaussRefinement p w hsupp f} := by
  rw [Metric.isOpen_iff]
  intro f hf
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨(p : ℝ) ^ (-(ofLex g).1), zpow_pos (p_pos_real p) _, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · obtain ⟨hval, _, heq⟩ := gaussRefinement_of_ne_zero p w hsupp hx0
      change WithTop.some g < gaussRefinement p w hsupp x
      rw [heq, WithTop.coe_lt_coe, Prod.Lex.lt_iff]
      left
      rw [norm_eq_zpow_neg_gaussInt p hx0, zpow_lt_zpow_iff_right₀ (one_lt_p_real p)] at hx
      change (ofLex g).1 < gaussInt p x
      omega
  · refine ⟨‖f‖, norm_pos_iff.mpr hf0, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    change (g : WithTop (ℤ ×ₗ H)) < gaussRefinement p w hsupp x
    rwa [gaussRefinement_locally_constant p w hsupp hf0 hx]

/-- Every Gauss refinement `v_w` is continuous into the order topology on `WithTop (ℤ ×ₗ H)`. -/
theorem gaussRefinement_continuous (w : AddValuation (Polynomial (ZMod p)) (WithTop H))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0)
    [TopologicalSpace (WithTop (ℤ ×ₗ H))] [OrderTopology (WithTop (ℤ ×ₗ H))] :
    Continuous (gaussRefinement p w hsupp) := by
  apply OrderTopology.continuous_iff.mpr
  intro t
  constructor
  · cases t with
    | top => simp
    | coe g => exact gaussRefinement_balls_open p w hsupp g
  · rw [Metric.isOpen_iff]
    intro f hf
    change gaussRefinement p w hsupp f < t at hf
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, AddValuation.map_zero] at hf
      exact not_top_lt hf
    refine ⟨‖f‖, norm_pos_iff.mpr hf0, fun x hx => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    change gaussRefinement p w hsupp x < t
    rwa [gaussRefinement_locally_constant p w hsupp hf0 hx]

end GeneralRefinement

/-! #### Calibration and Berkovich coarsening for `H = ℤ` -/

/-- The norm control on `TateDisk p`. -/
def normControl : BoundedSpectrum.Control (TateDisk p) where
  value f := ‖f‖
  nonneg := norm_nonneg
  mul_le := norm_mul_le

theorem scalar_p_nilpotent :
    Tendsto (fun n : ℕ => (scalar p (pUnit p : ℚ_[p])) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [pUnit_val, norm_C]
  exact Padic.norm_p_lt_one

theorem p_nnNorm_lt_one : (nnNormHom : ℚ_[p] →*₀ ℝ≥0) (pUnit p : ℚ_[p]) < 1 := by
  exact_mod_cast Padic.norm_p_lt_one (p := p)

theorem gaussRefinement_pUnit (w : AddValuation (Polynomial (ZMod p)) (WithTop ℤ))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) :
    gaussRefinement p w hsupp (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit := by
  rw [pUnit_val, gaussRefinement_scalar p w hsupp (p_ne_zero_padic p), Padic.valuation_p]
  rfl

/-- Every `ℤ`-valued Gauss refinement coarsens under `CalibratedValuationSpectrum` to the
exact rank-1 Gauss additive valuation `m(f)`. -/
theorem calibratedAddValuation_gaussRefinement
    (w : AddValuation (Polynomial (ZMod p)) (WithTop ℤ))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) (f : TateDisk p) :
    calibratedAddValuation (G := ℤ ×ₗ ℤ) (gaussRefinement p w hsupp) (gaussRefinement_pUnit p w hsupp)
      (gaussRefinement_balls_open p w hsupp) (scalar_p_nilpotent p) f =
      (gaussAddVal p f).map (Int.cast : ℤ → ℝ) := by
  by_cases hf : f = 0
  · subst hf
    simp [AddValuation.map_zero]
  · obtain ⟨hval, _, heq⟩ := gaussRefinement_of_ne_zero p w hsupp hf
    unfold calibratedAddValuation
    rw [normalizedAddValuation_apply, heq, liftTop_coe, gaussAddVal_of_ne_zero p hf]
    change WithTop.some (coarsen _ _ _) = WithTop.some (gaussInt p f : ℝ)
    congr 1
    exact coarsen_lex (gaussInt p f) hval

private theorem weight_rate_int {b : ℝ} (hb : 0 < b) (m : ℤ) :
    (RealValuationWeight.weight (RealValuationWeight.rate b) (WithTop.some (m : ℝ)) : ℝ) =
      b ^ m := by
  have hnat : ∀ n : ℕ,
      (RealValuationWeight.weight (RealValuationWeight.rate b) (WithTop.some (n : ℝ)) : ℝ) =
        b ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, pow_zero]
      change (RealValuationWeight.weight (RealValuationWeight.rate b) (0 : WithTop ℝ) : ℝ) = 1
      rw [RealValuationWeight.weight_zero]
      rfl
    | succ n ih =>
      have hcast : WithTop.some ((n + 1 : ℕ) : ℝ) =
          WithTop.some (n : ℝ) + (1 : WithTop ℝ) := by
        rw [Nat.cast_succ]
        rfl
      rw [hcast, RealValuationWeight.weight_add, NNReal.coe_mul, ih,
        RealValuationWeight.weight_one_rate hb, pow_succ]
  cases m with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast] using hnat n
  | negSucc n =>
    have hsum : WithTop.some ((-(n + 1 : ℕ) : ℤ) : ℝ) + WithTop.some ((n + 1 : ℕ) : ℝ) =
        (0 : WithTop ℝ) := by
      change WithTop.some (((-(n + 1 : ℕ) : ℤ) : ℝ) + ((n + 1 : ℕ) : ℝ)) = WithTop.some (0 : ℝ)
      congr 1
      push_cast
      ring
    have hmul :
        (RealValuationWeight.weight (RealValuationWeight.rate b)
            (WithTop.some ((-(n + 1 : ℕ) : ℤ) : ℝ)) : ℝ) *
          (RealValuationWeight.weight (RealValuationWeight.rate b)
            (WithTop.some ((n + 1 : ℕ) : ℝ)) : ℝ) = 1 := by
      rw [← NNReal.coe_mul, ← RealValuationWeight.weight_add, hsum, RealValuationWeight.weight_zero]
      rfl
    rw [hnat (n + 1)] at hmul
    have heq :
        (RealValuationWeight.weight (RealValuationWeight.rate b)
          (WithTop.some ((-(n + 1 : ℕ) : ℤ) : ℝ)) : ℝ) = (b ^ (n + 1))⁻¹ :=
      eq_inv_of_mul_eq_one_left hmul
    have hneg : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, heq, zpow_neg, zpow_natCast]

/-- Every `ℤ`-valued Gauss refinement calibrates to the exact Gauss norm `‖·‖₊` on `ℚ_p⟨T⟩`. -/
theorem calibratedSeminorm_gaussRefinement
    (w : AddValuation (Polynomial (ZMod p)) (WithTop ℤ))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (gaussRefinement p w hsupp) (scalar p) nnNormHom (pUnit p)
      (gaussRefinement_pUnit p w hsupp) (gaussRefinement_balls_open p w hsupp)
      (scalar_p_nilpotent p) f = ‖f‖₊ := by
  apply NNReal.coe_injective
  change (RealValuationWeight.weight (RealValuationWeight.rate (‖(p : ℚ_[p])‖ : ℝ))
    (calibratedAddValuation (G := ℤ ×ₗ ℤ) (gaussRefinement p w hsupp)
      (gaussRefinement_pUnit p w hsupp)
      (gaussRefinement_balls_open p w hsupp) (scalar_p_nilpotent p) f) : ℝ) = ‖f‖
  rw [calibratedAddValuation_gaussRefinement p w hsupp f]
  by_cases hf : f = 0
  · subst hf
    simp [AddValuation.map_zero]
  · rw [gaussAddVal_of_ne_zero p hf]
    change (RealValuationWeight.weight (RealValuationWeight.rate (‖(p : ℚ_[p])‖ : ℝ))
      (WithTop.some (gaussInt p f : ℝ)) : ℝ) = ‖f‖
    rw [norm_p_padic, weight_rate_int (inv_pos.mpr (p_pos_real p)) (gaussInt p f),
      inv_zpow', ← norm_eq_zpow_neg_gaussInt p hf]

/-- Every `ℤ`-valued Gauss refinement (including `vInf`) lands at the rank-1 Gauss point `η` in
the Book's bounded multiplicative seminorm spectrum `BoundedSpectrum.locus`. -/
theorem calibratedSeminorm_gaussRefinement_mem_locus
    (w : AddValuation (Polynomial (ZMod p)) (WithTop ℤ))
    (hsupp : ∀ P : Polynomial (ZMod p), w P = ⊤ ↔ P = 0) :
    (fun f : TateDisk p =>
      (calibratedSeminorm (G := ℤ ×ₗ ℤ) (gaussRefinement p w hsupp) (scalar p) nnNormHom (pUnit p)
        (gaussRefinement_pUnit p w hsupp) (gaussRefinement_balls_open p w hsupp)
        (scalar_p_nilpotent p) f : ℝ)) ∈
      BoundedSpectrum.locus (scalar p) (fun a : ℚ_[p] => ((nnNormHom a : ℝ≥0) : ℝ))
        (normControl p) := by
  refine calibratedSeminorm_mem_locus (G := ℤ ×ₗ ℤ) (gaussRefinement p w hsupp) (scalar p)
    nnNormHom (pUnit p)
    (gaussRefinement_pUnit p w hsupp) (gaussRefinement_balls_open p w hsupp)
    (scalar_p_nilpotent p) (p_nnNorm_lt_one p)
    (fun _ _ h => gaussRefinement_scalar_norm_le p w hsupp h)
    (normControl p) (fun a b => dist_eq_norm a b)
    (by change ‖(1 : TateDisk p)‖ ≤ 1; rw [norm_one_tateDisk])
    (by change ‖scalar p ((pUnit p)⁻¹ : ℚ_[p])‖ ≤ _; rw [norm_C]; exact le_rfl)
    (by
      change ‖scalar p (pUnit p : ℚ_[p])‖ ≤ (‖((pUnit p)⁻¹ : ℚ_[p])‖ : ℝ)⁻¹
      rw [norm_C, norm_inv, inv_inv])

/-! ### Section 3: The Gauss-infinity counterexample `vInf` to raw `(ZR3)` and positive contrast -/

/-- The additive valuation at infinity on `𝔽_p[T]`: `P ↦ -deg P` (with `0 ↦ ⊤`). -/
def degreeAddVal : AddValuation (Polynomial (ZMod p)) (WithTop ℤ) :=
  AddValuation.of
    (fun P => @ite _ (P = 0) (Classical.propDecidable _) ⊤ (WithTop.some (-(P.natDegree : ℤ))))
    (by simp)
    (by
      rw [ite_eq_right one_ne_zero, Polynomial.natDegree_one]
      rfl)
    (by
      intro P Q
      by_cases hP : P = 0
      · subst hP; rw [zero_add]; exact min_le_right _ _
      by_cases hQ : Q = 0
      · subst hQ; rw [add_zero]; exact min_le_left _ _
      by_cases hPQ : P + Q = 0
      · simp [hPQ]
      simp only [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hPQ]
      have hdeg := Polynomial.natDegree_add_le P Q
      rcases le_max_iff.mp hdeg with h1 | h2
      · exact min_le_of_left_le (WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr h1)))
      · exact min_le_of_right_le (WithTop.coe_le_coe.mpr (neg_le_neg (Int.ofNat_le.mpr h2))))
    (by
      intro P Q
      by_cases hP : P = 0
      · simp [hP]
      by_cases hQ : Q = 0
      · simp [hQ]
      have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
      simp only [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hPQ]
      change WithTop.some _ = WithTop.some _ + WithTop.some _
      rw [← WithTop.coe_add, WithTop.coe_eq_coe, Polynomial.natDegree_mul hP hQ]
      omega)

theorem degreeAddVal_of_ne_zero {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    degreeAddVal p P = WithTop.some (-(P.natDegree : ℤ)) := by
  change (@ite _ (P = 0) (Classical.propDecidable _) ⊤ (WithTop.some (-(P.natDegree : ℤ)))) = _
  rw [ite_eq_right hP]

theorem degreeAddVal_top_iff (P : Polynomial (ZMod p)) :
    degreeAddVal p P = ⊤ ↔ P = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  · simp [degreeAddVal_of_ne_zero p hP, hP]

/-- The Gauss-infinity rank-2 valuation `v_∞(f) = (m(f), -deg P_f)` on `ℚ_p⟨T⟩`
(Yonoha's counterexample to raw `(ZR3)` in Hub #4075). -/
@[expose] def vInf : AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ)) :=
  gaussRefinement p (degreeAddVal p) (degreeAddVal_top_iff p)

theorem vInf_continuous :
    let _ : TopologicalSpace (WithTop (ℤ ×ₗ ℤ)) := Preorder.topology _
    Continuous (vInf p) := by
  let _ : TopologicalSpace (WithTop (ℤ ×ₗ ℤ)) := Preorder.topology _
  have : OrderTopology (WithTop (ℤ ×ₗ ℤ)) := ⟨rfl⟩
  exact gaussRefinement_continuous p (degreeAddVal p) (degreeAddVal_top_iff p)

theorem vInf_balls_open (g : ℤ ×ₗ ℤ) :
    IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ ℤ)) < vInf p f} :=
  gaussRefinement_balls_open p (degreeAddVal p) (degreeAddVal_top_iff p) g

theorem vInf_scalar {a : ℚ_[p]} (ha : a ≠ 0) :
    vInf p (scalar p a) = WithTop.some (toLex (a.valuation, (0 : ℤ))) :=
  gaussRefinement_scalar p (degreeAddVal p) (degreeAddVal_top_iff p) ha

theorem vInf_scalar_le_iff (a b : ℚ_[p]) :
    vInf p (scalar p a) ≤ vInf p (scalar p b) ↔ Padic.addValuation a ≤ Padic.addValuation b :=
  gaussRefinement_scalar_le_iff p (degreeAddVal p) (degreeAddVal_top_iff p) a b

/-- `v_∞(T) = (0, -1)`. -/
theorem vInf_coord : vInf p (coord p) = WithTop.some (toLex ((0 : ℤ), (-1 : ℤ))) := by
  obtain ⟨hval, hhval, heq⟩ :=
    gaussRefinement_of_ne_zero p (degreeAddVal p) (degreeAddVal_top_iff p) (coord_ne_zero p)
  change vInf p (coord p) = _ at heq
  rw [heq, gaussInt_coord]
  congr 1
  apply ofLex.injective
  ext
  · rfl
  · rw [resPoly_coord, degreeAddVal_of_ne_zero p Polynomial.X_ne_zero, Polynomial.natDegree_X] at hhval
    exact WithTop.coe_injective hhval

/-- `v_∞(T) < 0 = v_∞(1)`, even though `T ∈ A°` (`‖T^n‖ = 1` for every `n`). -/
theorem vInf_coord_lt_zero : vInf p (coord p) < (0 : WithTop (ℤ ×ₗ ℤ)) := by
  rw [vInf_coord]
  change WithTop.some (toLex ((0 : ℤ), (-1 : ℤ))) < WithTop.some (toLex ((0 : ℤ), (0 : ℤ)))
  exact WithTop.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩))

/-- `v_∞` fails boundedness on the power-bounded subring `A°`. -/
theorem vInf_not_bounded_on_powerBounded :
    ¬ ∀ f ∈ powerBoundedSubring p, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vInf p f := by
  intro h
  exact (vInf_coord_lt_zero p).not_ge (h (coord p) (coord_mem_powerBoundedSubring p))

/-- No valuation equivalent to `v_∞` (into any ordered value monoid) can be bounded on `A°`. -/
theorem vInf_equiv_not_bounded {Γ : Type*} [LinearOrderedAddCommMonoidWithTop Γ]
    (v' : AddValuation (TateDisk p) Γ) (heq : v'.IsEquiv (vInf p)) :
    v' (coord p) < 0 ∧ ¬ ∀ f ∈ powerBoundedSubring p, (0 : Γ) ≤ v' f := by
  have hlt : v' (coord p) < 0 := by
    rw [← v'.map_one]
    by_contra hge
    rw [not_lt] at hge
    have h1 : vInf p 1 ≤ vInf p (coord p) := (heq (coord p) 1).mp hge
    rw [AddValuation.map_one] at h1
    exact (vInf_coord_lt_zero p).not_ge h1
  exact ⟨hlt, fun hb => hlt.not_ge (hb (coord p) (coord_mem_powerBoundedSubring p))⟩

/-- The rational subdomain presentation `d = 1`, `bs = [1, T]` generates the unit ideal. -/
theorem unitDiskAdmits : Admits (1 : TateDisk p) [1, coord p] :=
  admits_unit (e := (1 : (TateDisk p)ˣ)) (by simp)

/-- Direct `(ZR1)` rational-site test: the unit-disk rational open `domain v 1 [1, T]` contains
every `A°`-bounded valuation, yet excludes any point whose valuation is equivalent to `v_∞`. -/
theorem not_mem_unitDiskDomain_vInf {X : Type*} {G : X → Type*}
    [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
    (v : (x : X) → AddValuation (TateDisk p) (WithTop (G x))) {xInf : X}
    (hxInf : (v xInf).IsEquiv (vInf p)) :
    xInf ∉ domain v 1 [1, coord p] := by
  rintro ⟨_, hmem⟩
  have hle : v xInf 1 ≤ v xInf (coord p) := hmem (coord p) (by simp)
  rw [(v xInf).map_one] at hle
  exact (vInf_equiv_not_bounded p (v xInf) hxInf).1.not_ge hle

theorem mem_unitDiskDomain_of_powerBounded {X : Type*} {G : X → Type*}
    [∀ x, AddCommGroup (G x)] [∀ x, LinearOrder (G x)] [∀ x, IsOrderedAddMonoid (G x)]
    (v : (x : X) → AddValuation (TateDisk p) (WithTop (G x))) {x : X}
    (hb : ∀ f ∈ powerBoundedSubring p, (0 : WithTop (G x)) ≤ v x f) :
    x ∈ domain v 1 [1, coord p] := by
  refine ⟨by rw [(v x).map_one]; exact WithTop.coe_ne_top, ?_⟩
  intro b hbm
  rw [(v x).map_one]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
  rcases hbm with rfl | rfl
  · rw [(v x).map_one]
  · exact hb (coord p) (coord_mem_powerBoundedSubring p)

/-! #### Positive contrast: prime-order refinements `vPrime h` (including `vZero = vPrime X`) -/

/-- Additive `h`-adic valuation on `𝔽_p[T]` into `WithTop ℤ` for an irreducible polynomial `h`. -/
@[expose] def primeAddVal {h : Polynomial (ZMod p)} (hh : Irreducible h) :
    AddValuation (Polynomial (ZMod p)) (WithTop ℤ) :=
  (multiplicity_addValuation (UniqueFactorizationMonoid.irreducible_iff_prime.mp hh)).map
    { toFun := fun n => match n with
        | ⊤ => ⊤
        | (k : ℕ) => WithTop.some (k : ℤ)
      map_zero' := rfl
      map_add' := fun a b => by
        cases a with
        | top => cases b <;> rfl
        | coe a =>
          cases b with
          | top => rfl
          | coe b =>
            change WithTop.some ((a + b : ℕ) : ℤ) = WithTop.some (a : ℤ) + WithTop.some (b : ℤ)
            rw [← WithTop.coe_add, WithTop.coe_eq_coe, Nat.cast_add]
      monotone' := fun a b hab => by
        cases a with
        | top =>
          cases b with
          | top => exact le_rfl
          | coe b => exact absurd hab (not_le.mpr (WithTop.coe_lt_top b))
        | coe a =>
          cases b with
          | top => exact le_top
          | coe b =>
            exact WithTop.coe_le_coe.mpr (Int.ofNat_le.mpr (WithTop.coe_le_coe.mp hab)) }
    rfl

theorem primeAddVal_apply {h : Polynomial (ZMod p)} (hh : Irreducible h)
    (P : Polynomial (ZMod p)) :
    primeAddVal p hh P =
      match emultiplicity h P with
      | ⊤ => ⊤
      | (k : ℕ) => WithTop.some (k : ℤ) := rfl

theorem primeAddVal_top_iff {h : Polynomial (ZMod p)} (hh : Irreducible h)
    (P : Polynomial (ZMod p)) :
    primeAddVal p hh P = ⊤ ↔ P = 0 := by
  rw [primeAddVal_apply]
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  cases hem : emultiplicity h P with
  | top =>
    constructor
    · intro _
      by_contra hP
      have hfin : FiniteMultiplicity h P :=
        FiniteMultiplicity.of_not_isUnit hprime.not_isUnit hP
      exact (finiteMultiplicity_iff_emultiplicity_ne_top.mp hfin) hem
    · intro _; rfl
  | coe k =>
    constructor
    · intro htop
      exact absurd htop WithTop.coe_ne_top
    · intro hP
      rw [hP, emultiplicity_zero_right] at hem
      exact absurd hem WithTop.top_ne_coe

theorem primeAddVal_nonneg {h : Polynomial (ZMod p)} (hh : Irreducible h)
    (P : Polynomial (ZMod p)) :
    (0 : WithTop ℤ) ≤ primeAddVal p hh P := by
  rw [primeAddVal_apply]
  cases emultiplicity h P with
  | top => exact le_top
  | coe k => exact WithTop.coe_le_coe.mpr (Int.natCast_nonneg k)

theorem primeAddVal_self {h : Polynomial (ZMod p)} (hh : Irreducible h) :
    primeAddVal p hh h = WithTop.some (1 : ℤ) := by
  rw [primeAddVal_apply]
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  have h1 : emultiplicity h h = 1 := by
    apply le_antisymm
    · by_contra hgt
      rw [not_le] at hgt
      have h2 : (2 : ℕ∞) ≤ emultiplicity h h := by
        cases hem : emultiplicity h h with
        | top => exact le_top
        | coe k =>
          rw [hem] at hgt
          have hk : 1 < k := WithTop.coe_lt_coe.mp hgt
          exact WithTop.coe_le_coe.mpr hk
      have hdvd : h ^ 2 ∣ h := pow_dvd_of_le_emultiplicity h2
      rcases hdvd with ⟨c, hc⟩
      have h1' : h * (h * c) = h * 1 := by
        calc h * (h * c) = h ^ 2 * c := by ring
          _ = h := hc.symm
          _ = h * 1 := (mul_one h).symm
      have hunit : h * c = 1 := mul_left_cancel₀ hprime.ne_zero h1'
      exact hh.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, hunit⟩)
    · exact le_emultiplicity_of_pow_dvd (by simp)
  rw [h1]
  rfl

theorem primeAddVal_eq_zero_iff {h : Polynomial (ZMod p)} (hh : Irreducible h)
    {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    primeAddVal p hh P = 0 ↔ ¬ h ∣ P := by
  rw [primeAddVal_apply]
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
  have hfin : FiniteMultiplicity h P := FiniteMultiplicity.of_not_isUnit hprime.not_isUnit hP
  obtain ⟨k, hk⟩ :=
    WithTop.ne_top_iff_exists.mp (finiteMultiplicity_iff_emultiplicity_ne_top.mp hfin)
  rw [← hk]
  constructor
  · intro h0 hdvd
    have hk0 : k = 0 := by
      have : WithTop.some (k : ℤ) = WithTop.some (0 : ℤ) := h0
      exact Int.ofNat.inj (WithTop.coe_injective this)
    have h1 : (1 : ℕ∞) ≤ emultiplicity h P := le_emultiplicity_of_pow_dvd (by simpa using hdvd)
    rw [← hk, hk0] at h1
    have : (1 : ℕ) ≤ 0 := WithTop.coe_le_coe.mp h1
    omega
  · intro hndvd
    have hk0 : emultiplicity h P = 0 := emultiplicity_eq_zero.mpr hndvd
    rw [← hk] at hk0
    have : k = 0 := WithTop.coe_injective hk0
    rw [this]
    rfl

/-- The bounded Gauss refinement `v_h(f) = (m(f), ord_h P_f)` attached to an irreducible
polynomial `h ∈ 𝔽_p[T]`. -/
@[expose] def vPrime {h : Polynomial (ZMod p)} (hh : Irreducible h) :
    AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ)) :=
  gaussRefinement p (primeAddVal p hh) (primeAddVal_top_iff p hh)

/-- Every prime refinement `v_h` is bounded on `A°`. -/
theorem vPrime_bounded_on_powerBounded {h : Polynomial (ZMod p)} (hh : Irreducible h)
    (f : TateDisk p) (hf : f ∈ powerBoundedSubring p) :
    (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vPrime p hh f := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  obtain ⟨hval, hhval, heq⟩ :=
    gaussRefinement_of_ne_zero p (primeAddVal p hh) (primeAddVal_top_iff p hh) hf0
  change vPrime p hh f = _ at heq
  rw [heq]
  have hm : 0 ≤ gaussInt p f := by
    rw [mem_powerBoundedSubring, norm_eq_zpow_neg_gaussInt p hf0] at hf
    have hf' : (p : ℝ) ^ (-gaussInt p f) ≤ (p : ℝ) ^ (0 : ℤ) := by simpa using hf
    have := (zpow_le_zpow_iff_right₀ (one_lt_p_real p)).mp hf'
    omega
  change WithTop.some (toLex ((0 : ℤ), (0 : ℤ))) ≤ WithTop.some (toLex (gaussInt p f, hval))
  rw [WithTop.coe_le_coe, Prod.Lex.le_iff]
  rcases lt_or_eq_of_le hm with hlt | heq'
  · exact Or.inl hlt
  · refine Or.inr ⟨heq', ?_⟩
    apply WithTop.coe_le_coe.mp
    change (0 : WithTop ℤ) ≤ WithTop.some hval
    rw [hhval]
    exact primeAddVal_nonneg p hh _

/-- Concrete positive contrast: `v_0(f) = (m(f), ord_T P_f)` (origin refinement). -/
@[expose] def vZero : AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ)) :=
  vPrime p (Polynomial.irreducible_X (R := ZMod p))

theorem vZero_bounded_on_powerBounded (f : TateDisk p) (hf : f ∈ powerBoundedSubring p) :
    (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vZero p f :=
  vPrime_bounded_on_powerBounded p (Polynomial.irreducible_X (R := ZMod p)) f hf

theorem vZero_coord : vZero p (coord p) = WithTop.some (toLex ((0 : ℤ), (1 : ℤ))) := by
  obtain ⟨hval, hhval, heq⟩ :=
    gaussRefinement_of_ne_zero p (primeAddVal p (Polynomial.irreducible_X (R := ZMod p)))
      (primeAddVal_top_iff p (Polynomial.irreducible_X (R := ZMod p))) (coord_ne_zero p)
  change vZero p (coord p) = _ at heq
  rw [heq, gaussInt_coord]
  congr 1
  apply ofLex.injective
  ext
  · rfl
  · rw [resPoly_coord, primeAddVal_self] at hhval
    exact WithTop.coe_injective hhval

/-- `v_∞` and `v_0` are inequivalent raw valuations, yet calibrate to the exact same rank-1
Gauss seminorm `‖·‖₊` in `BoundedSpectrum.Points`. -/
theorem not_isEquiv_vInf_vZero : ¬ (vInf p).IsEquiv (vZero p) := by
  intro heq
  have h0 : (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vZero p (coord p) :=
    vZero_bounded_on_powerBounded p (coord p) (coord_mem_powerBoundedSubring p)
  rw [← (vZero p).map_one] at h0
  have h1 : vInf p 1 ≤ vInf p (coord p) := (heq (coord p) 1).mpr h0
  rw [(vInf p).map_one] at h1
  exact (vInf_coord_lt_zero p).not_ge h1

theorem vInf_pUnit : vInf p (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit :=
  gaussRefinement_pUnit p (degreeAddVal p) (degreeAddVal_top_iff p)

theorem vZero_pUnit : vZero p (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit :=
  gaussRefinement_pUnit p (primeAddVal p (Polynomial.irreducible_X (R := ZMod p)))
    (primeAddVal_top_iff p (Polynomial.irreducible_X (R := ZMod p)))

theorem vZero_balls_open (g : ℤ ×ₗ ℤ) :
    IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ ℤ)) < vZero p f} :=
  gaussRefinement_balls_open p (primeAddVal p (Polynomial.irreducible_X (R := ZMod p)))
    (primeAddVal_top_iff p (Polynomial.irreducible_X (R := ZMod p))) g

theorem calibratedSeminorm_vInf (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (vInf p) (scalar p) nnNormHom (pUnit p)
      (vInf_pUnit p) (vInf_balls_open p) (scalar_p_nilpotent p) f = ‖f‖₊ :=
  calibratedSeminorm_gaussRefinement p (degreeAddVal p) (degreeAddVal_top_iff p) f

theorem calibratedSeminorm_vZero (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (vZero p) (scalar p) nnNormHom (pUnit p)
      (vZero_pUnit p) (vZero_balls_open p) (scalar_p_nilpotent p) f = ‖f‖₊ :=
  calibratedSeminorm_gaussRefinement p (primeAddVal p (Polynomial.irreducible_X (R := ZMod p)))
    (primeAddVal_top_iff p (Polynomial.irreducible_X (R := ZMod p))) f

theorem calibratedSeminorm_vInf_eq_calibratedSeminorm_vZero (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (vInf p) (scalar p) nnNormHom (pUnit p)
      (vInf_pUnit p) (vInf_balls_open p) (scalar_p_nilpotent p) f =
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (vZero p) (scalar p) nnNormHom (pUnit p)
      (vZero_pUnit p) (vZero_balls_open p) (scalar_p_nilpotent p) f := by
  rw [calibratedSeminorm_vInf, calibratedSeminorm_vZero]

/-! ### Section 4: Arbitrary-rank classification of Gauss refinements and exact specialization fibers

Following `@Yonoha`'s exact fiber calculation in
[Hub #4075 comment](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4075#issuecomment-8042872912):
1. The rank-1 Gauss point `η` has no strict generization among scalar-positive valuations of
   arbitrary value-group rank (`gaussAddVal_no_strict_generization`).
2. Every additive valuation `w : AddValuation (TateDisk p) (WithTop G)` of arbitrary ordered
   value-group rank `G` that specializes from `η` (`(∀ f, w f = ⊤ ↔ f = 0)` and
   `∀ f g, w f ≤ w g → gaussAddVal p f ≤ gaussAddVal p g`) is equivalent to a unique member of
   the explicit family `fiberValuation p : RawGaussFiber p → AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ))`
   indexed by `Option (PrimeSpectrum (Polynomial (ZMod p)))`, and is bounded on `A°` iff its
   index is not `infPoint p` (`existsUnique_fiberValuation_isEquiv`).
3. Equipped with the Book's rational comparison topology `RationalValuationTopology.rationalTopology`,
   the raw Gauss specialization closure `RawGaussFiber p` is homeomorphic to
   `|ℙ¹_{𝔽_p}| = ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))`
   (`rawFiberHomeoProj`), while the bounded `Spa(A, A°)` specialization closure `BoundedGaussFiber p`
   is homeomorphic to `|𝔸¹_{𝔽_p}| = PrimeSpectrum (Polynomial (ZMod p))` (`boundedFiberHomeo`),
   with the bounded inclusion matching the standard affine open `basicOpen (X 0)` whose complement
   is `{∞}`.
-/

private theorem isEquiv_iff_le {R G H : Type*} [Ring R]
    [LinearOrderedAddCommMonoidWithTop G] [LinearOrderedAddCommMonoidWithTop H]
    (v₁ : AddValuation R G) (v₂ : AddValuation R H) :
    v₁.IsEquiv v₂ ↔ ∀ a b, v₁ a ≤ v₁ b ↔ v₂ a ≤ v₂ b :=
  ⟨fun h a b => h b a, fun h a b => h b a⟩

/-! #### 4.1 No strict generization of the rank-1 Gauss point `η` -/

/-- The rank-1 Gauss valuation `η` admits no strict generization among arbitrary-rank additive
valuations `w` with `w(p) > 0`. -/
theorem gaussAddVal_no_strict_generization {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (w : AddValuation (TateDisk p) (WithTop G)) {u : G}
    (hu : 0 < u) (hwp : w (scalar p (p : ℚ_[p])) = WithTop.some u)
    (hsupp : ∀ f, w f = ⊤ ↔ f = 0)
    (hgen : ∀ f g, gaussAddVal p f ≤ gaussAddVal p g → w f ≤ w g) :
    w.IsEquiv (gaussAddVal p) := by
  rw [isEquiv_iff_le]
  intro a b
  constructor
  · intro hwa
    by_cases ha : a = 0
    · subst ha
      rw [w.map_zero, top_le_iff, hsupp] at hwa
      subst hwa
      exact le_rfl
    by_cases hb : b = 0
    · subst hb; simp
    rw [gaussAddVal_of_ne_zero p ha, gaussAddVal_of_ne_zero p hb, WithTop.coe_le_coe]
    by_contra hgt
    rw [not_le] at hgt
    let k : ℕ := (gaussInt p a - gaussInt p b).toNat
    have hk_pos : 0 < k := by omega
    have hk_eq : (k : ℤ) = gaussInt p a - gaussInt p b := by omega
    let pk : TateDisk p := scalar p ((p : ℚ_[p]) ^ k)
    have hpk_ne : pk ≠ 0 := scalar_ne_zero p (pow_ne_zero k (p_ne_zero_padic p))
    have hm_eq : gaussInt p (pk * b) = gaussInt p a := by
      have h1 : gaussInt p pk = (k : ℤ) := by
        dsimp only [pk]
        rw [gaussInt_scalar p (pow_ne_zero k (p_ne_zero_padic p)), Padic.valuation_pow,
          Padic.valuation_p, mul_one]
      rw [gaussInt_mul p hpk_ne hb, h1, hk_eq]
      omega
    have hgm_eq : gaussAddVal p (pk * b) = gaussAddVal p a := by
      rw [gaussAddVal_of_ne_zero p (mul_ne_zero hpk_ne hb), gaussAddVal_of_ne_zero p ha, hm_eq]
    have hw_eq : w (pk * b) = w a :=
      le_antisymm (hgen _ _ hgm_eq.le) (hgen _ _ hgm_eq.symm.le)
    have hw_pk : w pk = WithTop.some (k • u) := by
      dsimp only [pk]
      rw [map_pow, w.map_pow, hwp, ← WithTop.coe_nsmul]
    obtain ⟨gb, hgb⟩ := WithTop.ne_top_iff_exists.mp (fun h => hb ((hsupp b).mp h))
    have hwa_val : w a = WithTop.some (k • u + gb) := by
      rw [← hw_eq, w.map_mul, hw_pk, ← hgb, ← WithTop.coe_add]
    rw [hwa_val, ← hgb, WithTop.coe_le_coe] at hwa
    have hku : 0 < k • u := nsmul_pos hu hk_pos.ne'
    have hlt : gb < k • u + gb := lt_add_of_pos_left gb hku
    exact hlt.not_ge hwa
  · exact hgen a b

/-! #### 4.2 Explicit Gauss specialization fiber family `RawGaussFiber p` -/

/-- The trivial additive valuation on `𝔽_p[T]` (`0 ↦ ⊤`, nonzero `↦ 0`). -/
def trivialPolyAddVal : AddValuation (Polynomial (ZMod p)) (WithTop ℤ) :=
  AddValuation.of
    (fun P => @ite _ (P = 0) (Classical.propDecidable _) ⊤ (0 : WithTop ℤ))
    (by simp)
    (by rw [ite_eq_right one_ne_zero])
    (by
      intro P Q
      by_cases hP : P = 0
      · subst hP; rw [zero_add]; exact min_le_right _ _
      by_cases hQ : Q = 0
      · subst hQ; rw [add_zero]; exact min_le_left _ _
      by_cases hPQ : P + Q = 0
      · simp [hPQ]
      rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hPQ]
      exact le_rfl)
    (by
      intro P Q
      by_cases hP : P = 0
      · simp [hP]
      by_cases hQ : Q = 0
      · simp [hQ]
      rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right (mul_ne_zero hP hQ), add_zero])

theorem trivialPolyAddVal_of_ne_zero {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    trivialPolyAddVal p P = 0 := by
  change (@ite _ (P = 0) (Classical.propDecidable _) ⊤ (0 : WithTop ℤ)) = 0
  rw [ite_eq_right hP]

theorem trivialPolyAddVal_top_iff (P : Polynomial (ZMod p)) :
    trivialPolyAddVal p P = ⊤ ↔ P = 0 := by
  by_cases hP : P = 0
  · simp [hP]
  · simp [trivialPolyAddVal_of_ne_zero p hP, hP]

/-- The rank-1 Gauss point `η` realized in the common value group `WithTop (ℤ ×ₗ ℤ)`. -/
@[expose] def vEta : AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ)) :=
  gaussRefinement p (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p)

theorem vEta_of_ne_zero {f : TateDisk p} (hf : f ≠ 0) :
    vEta p f = WithTop.some (toLex (gaussInt p f, (0 : ℤ))) := by
  obtain ⟨hval, hhval, heq⟩ :=
    gaussRefinement_of_ne_zero p (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p) hf
  change vEta p f = _ at heq
  rw [heq]
  congr 1
  apply ofLex.injective
  ext
  · rfl
  · rw [trivialPolyAddVal_of_ne_zero p (resPoly_ne_zero p hf)] at hhval
    exact WithTop.coe_injective hhval

theorem vEta_isEquiv_gaussAddVal : (vEta p).IsEquiv (gaussAddVal p) := by
  rw [isEquiv_iff_le]
  intro a b
  by_cases ha : a = 0
  · subst ha
    simp only [AddValuation.map_zero, top_le_iff]
    exact (gaussRefinement_top_iff p _ _ b).trans (gaussAddVal_top_iff p b).symm
  by_cases hb : b = 0
  · subst hb; simp
  rw [vEta_of_ne_zero p ha, vEta_of_ne_zero p hb, gaussAddVal_of_ne_zero p ha,
    gaussAddVal_of_ne_zero p hb, WithTop.coe_le_coe, WithTop.coe_le_coe, Prod.Lex.le_iff]
  constructor
  · rintro (hlt | ⟨heq, _⟩)
    · exact hlt.le
    · exact heq.le
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, le_rfl⟩

theorem vEta_bounded_on_powerBounded (f : TateDisk p) (hf : f ∈ powerBoundedSubring p) :
    (0 : WithTop (ℤ ×ₗ ℤ)) ≤ vEta p f := by
  rw [← (vEta p).map_one, (isEquiv_iff_le _ _).mp (vEta_isEquiv_gaussAddVal p) 1 f,
    gaussAddVal_le_iff_norm_ge, norm_one_tateDisk]
  exact hf

/-- Every nonzero prime ideal of `𝔽_p[T]` is generated by an irreducible polynomial. -/
private theorem exists_irreducible_gen {P : PrimeSpectrum (Polynomial (ZMod p))}
    (hP : P.asIdeal ≠ ⊥) :
    ∃ h : Polynomial (ZMod p), Irreducible h ∧ Ideal.span {h} = P.asIdeal := by
  obtain ⟨h, hh⟩ := IsPrincipalIdealRing.principal P.asIdeal
  have hne : h ≠ 0 := by
    intro h0
    apply hP
    rw [hh, h0, Ideal.span_singleton_eq_bot]
  have hprime : Prime h := by
    have hh' : P.asIdeal = Ideal.span {h} := hh
    have hsp : (Ideal.span {h}).IsPrime := by rw [← hh']; exact P.isPrime
    exact (Ideal.span_singleton_prime hne).mp hsp
  exact ⟨h, UniqueFactorizationMonoid.irreducible_iff_prime.mpr hprime, hh.symm⟩

private def primeGen {P : PrimeSpectrum (Polynomial (ZMod p))} (hP : P.asIdeal ≠ ⊥) :
    Polynomial (ZMod p) :=
  Classical.choose (exists_irreducible_gen p hP)

private theorem primeGen_irreducible {P : PrimeSpectrum (Polynomial (ZMod p))}
    (hP : P.asIdeal ≠ ⊥) : Irreducible (primeGen p hP) :=
  (Classical.choose_spec (exists_irreducible_gen p hP)).1

private theorem span_primeGen {P : PrimeSpectrum (Polynomial (ZMod p))} (hP : P.asIdeal ≠ ⊥) :
    Ideal.span {primeGen p hP} = P.asIdeal :=
  (Classical.choose_spec (exists_irreducible_gen p hP)).2

/-- Underlying type of the raw Gauss specialization fiber `closure {η}_raw`, indexed by
`Option (PrimeSpectrum (Polynomial (ZMod p)))` (`⟨some ⊥⟩` = `η`, `⟨some (h)⟩` = finite closed
point, `⟨none⟩` = `∞`). Defined as a structure wrapper so its `TopologicalSpace` instance is
cleanly the Book's `RationalValuationTopology.rationalTopology`. -/
@[ext]
structure RawGaussFiber where
  toOption : Option (PrimeSpectrum (Polynomial (ZMod p)))

/-- The generic (rank-1 Gauss) point `η` in `RawGaussFiber p`. -/
@[expose] def etaPoint : RawGaussFiber p := ⟨some ⊥⟩

/-- The Gauss-infinity point `∞` in `RawGaussFiber p`. -/
@[expose] def infPoint : RawGaussFiber p := ⟨none⟩

/-- The finite closed point `(h)` in `RawGaussFiber p` attached to an irreducible `h ∈ 𝔽_p[T]`. -/
@[expose] def closedPoint {h : Polynomial (ZMod p)} (hh : Irreducible h) : RawGaussFiber p :=
  ⟨some ⟨Ideal.span {h},
    (Ideal.span_singleton_prime hh.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hh)⟩⟩

/-- The explicit family of continuous scalar-extending valuations on `ℚ_p⟨T⟩` covering the
entire raw Gauss specialization fiber, all taking values in `WithTop (ℤ ×ₗ ℤ)`. -/
def fiberValuation (x : RawGaussFiber p) : AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ)) :=
  match x.toOption with
  | none => vInf p
  | some P =>
    @dite _ (P.asIdeal = ⊥) (Classical.propDecidable _)
      (fun _ => vEta p)
      (fun hP => vPrime p (primeGen_irreducible p hP))

@[simp]
theorem fiberValuation_inf : fiberValuation p (infPoint p) = vInf p := by
  unfold fiberValuation infPoint; rfl

theorem fiberValuation_eta : fiberValuation p (etaPoint p) = vEta p := by
  unfold fiberValuation etaPoint
  exact dite_eq_left rfl

private theorem fiberValuation_some_bot {P : PrimeSpectrum (Polynomial (ZMod p))}
    (hP : P.asIdeal = ⊥) : fiberValuation p ⟨some P⟩ = vEta p := by
  unfold fiberValuation
  exact dite_eq_left hP

private theorem fiberValuation_some_ne_bot {P : PrimeSpectrum (Polynomial (ZMod p))}
    (hP : P.asIdeal ≠ ⊥) : fiberValuation p ⟨some P⟩ = vPrime p (primeGen_irreducible p hP) := by
  unfold fiberValuation
  exact dite_eq_right hP

theorem fiberValuation_closedPoint_isEquiv {h : Polynomial (ZMod p)} (hh : Irreducible h) :
    (fiberValuation p (closedPoint p hh)).IsEquiv (vPrime p hh) := by
  let P : PrimeSpectrum (Polynomial (ZMod p)) :=
    ⟨Ideal.span {h}, (Ideal.span_singleton_prime hh.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hh)⟩
  have hne : P.asIdeal ≠ ⊥ := by
    change Ideal.span {h} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hh.ne_zero
  change (fiberValuation p ⟨some P⟩).IsEquiv (vPrime p hh)
  rw [fiberValuation_some_ne_bot p hne]
  have hassoc : Associated (primeGen p hne) h := by
    rw [← Ideal.span_singleton_eq_span_singleton]
    exact span_primeGen p hne
  have heq_w : primeAddVal p (primeGen_irreducible p hne) = primeAddVal p hh := by
    ext Q
    rw [primeAddVal_apply, primeAddVal_apply]
    have hem : emultiplicity (primeGen p hne) Q = emultiplicity h Q := by
      rcases hassoc with ⟨u, hu⟩
      have hdvd_iff : ∀ n : ℕ, (primeGen p hne) ^ n ∣ Q ↔ h ^ n ∣ Q := by
        intro n
        rw [← hu, mul_pow]
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨((u⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p)) ^ n * c, ?_⟩
          calc Q = (primeGen p hne) ^ n * c := hc
            _ = (primeGen p hne) ^ n * ((u : Polynomial (ZMod p)) *
                  ((u⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p))) ^ n * c := by
                rw [Units.mul_inv, one_pow, mul_one]
            _ = (primeGen p hne) ^ n * (u : Polynomial (ZMod p)) ^ n *
                  (((u⁻¹ : (Polynomial (ZMod p))ˣ) : Polynomial (ZMod p)) ^ n * c) := by
                rw [mul_pow]; ring
        · rintro ⟨c, hc⟩
          exact ⟨(u : Polynomial (ZMod p)) ^ n * c, by rw [hc]; ring⟩
      have hle : ∀ {a b : Polynomial (ZMod p)}, (∀ n : ℕ, a ^ n ∣ Q → b ^ n ∣ Q) →
          emultiplicity a Q ≤ emultiplicity b Q := by
        intro a b hab
        cases ha : emultiplicity a Q with
        | top =>
          have hall : ∀ n : ℕ, b ^ n ∣ Q := fun n =>
            hab n (pow_dvd_of_le_emultiplicity (ha ▸ le_top))
          have hnotfin : ¬ FiniteMultiplicity b Q := by
            rintro ⟨n, hn⟩
            exact hn (hall (n + 1))
          rw [emultiplicity_eq_top.mpr hnotfin]
        | coe k =>
          exact le_emultiplicity_of_pow_dvd (hab k (pow_dvd_of_le_emultiplicity ha.ge))
      exact le_antisymm (hle fun n hn => (hdvd_iff n).mp hn) (hle fun n hn => (hdvd_iff n).mpr hn)
    rw [hem]
  have hv : vPrime p (primeGen_irreducible p hne) = vPrime p hh := by
    ext f
    by_cases hf : f = 0
    · subst hf; simp
    obtain ⟨h1, hh1, he1⟩ := gaussRefinement_of_ne_zero p (H := ℤ)
      (primeAddVal p (primeGen_irreducible p hne)) (primeAddVal_top_iff p (primeGen_irreducible p hne)) hf
    obtain ⟨h2, hh2, he2⟩ := gaussRefinement_of_ne_zero p (H := ℤ)
      (primeAddVal p hh) (primeAddVal_top_iff p hh) hf
    change vPrime p (primeGen_irreducible p hne) f = _ at he1
    change vPrime p hh f = _ at he2
    rw [he1, he2]
    congr 1
    apply ofLex.injective
    ext
    · rfl
    · rw [heq_w] at hh1
      exact WithTop.coe_injective (hh1.trans hh2.symm)
  rw [hv]

theorem fiberValuation_pUnit (x : RawGaussFiber p) :
    fiberValuation p x (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit := by
  rcases x with ⟨none | P⟩
  · exact vInf_pUnit p
  · by_cases hP : P.asIdeal = ⊥
    · rw [fiberValuation_some_bot p hP]
      exact gaussRefinement_pUnit p (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p)
    · rw [fiberValuation_some_ne_bot p hP]
      exact gaussRefinement_pUnit p (primeAddVal p (primeGen_irreducible p hP))
        (primeAddVal_top_iff p (primeGen_irreducible p hP))

theorem fiberValuation_balls_open (x : RawGaussFiber p) (g : ℤ ×ₗ ℤ) :
    IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ ℤ)) < fiberValuation p x f} := by
  rcases x with ⟨none | P⟩
  · exact vInf_balls_open p g
  · by_cases hP : P.asIdeal = ⊥
    · rw [fiberValuation_some_bot p hP]
      exact gaussRefinement_balls_open p _ _ g
    · rw [fiberValuation_some_ne_bot p hP]
      exact gaussRefinement_balls_open p _ _ g

theorem fiberValuation_continuous (x : RawGaussFiber p) :
    let _ : TopologicalSpace (WithTop (ℤ ×ₗ ℤ)) := Preorder.topology _
    Continuous (fiberValuation p x) := by
  let _ : TopologicalSpace (WithTop (ℤ ×ₗ ℤ)) := Preorder.topology _
  have : OrderTopology (WithTop (ℤ ×ₗ ℤ)) := ⟨rfl⟩
  rcases x with ⟨none | P⟩
  · exact vInf_continuous p
  · by_cases hP : P.asIdeal = ⊥
    · rw [fiberValuation_some_bot p hP]
      exact gaussRefinement_continuous p _ _
    · rw [fiberValuation_some_ne_bot p hP]
      exact gaussRefinement_continuous p _ _

theorem fiberValuation_scalar (x : RawGaussFiber p) {a : ℚ_[p]} (ha : a ≠ 0) :
    fiberValuation p x (scalar p a) = WithTop.some (toLex (a.valuation, (0 : ℤ))) := by
  rcases x with ⟨none | P⟩
  · exact vInf_scalar p ha
  · by_cases hP : P.asIdeal = ⊥
    · rw [fiberValuation_some_bot p hP]; exact gaussRefinement_scalar p _ _ ha
    · rw [fiberValuation_some_ne_bot p hP]; exact gaussRefinement_scalar p _ _ ha

theorem fiberValuation_top_iff (x : RawGaussFiber p) (f : TateDisk p) :
    fiberValuation p x f = ⊤ ↔ f = 0 := by
  rcases x with ⟨none | P⟩
  · exact gaussRefinement_top_iff p _ _ f
  · by_cases hP : P.asIdeal = ⊥
    · rw [fiberValuation_some_bot p hP]; exact gaussRefinement_top_iff p _ _ f
    · rw [fiberValuation_some_ne_bot p hP]; exact gaussRefinement_top_iff p _ _ f

private theorem calibratedSeminorm_congr
    {v₁ v₂ : AddValuation (TateDisk p) (WithTop (ℤ ×ₗ ℤ))} (h : v₁ = v₂)
    (hv₁ : v₁ (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit)
    (hv₂ : v₂ (scalar p (pUnit p : ℚ_[p])) = WithTop.some lexUnit)
    (ho₁ : ∀ g : ℤ ×ₗ ℤ, IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ ℤ)) < v₁ f})
    (ho₂ : ∀ g : ℤ ×ₗ ℤ, IsOpen {f : TateDisk p | (g : WithTop (ℤ ×ₗ ℤ)) < v₂ f})
    (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) v₁ (scalar p) nnNormHom (pUnit p) hv₁ ho₁
      (scalar_p_nilpotent p) f =
    calibratedSeminorm (G := ℤ ×ₗ ℤ) v₂ (scalar p) nnNormHom (pUnit p) hv₂ ho₂
      (scalar_p_nilpotent p) f := by
  subst h; rfl

/-- Every point of `RawGaussFiber p` (including `∞`) calibrates to the exact same rank-1 Gauss
seminorm `‖·‖₊` in `BoundedSpectrum.Points`. -/
theorem fiberValuation_calibratedSeminorm (x : RawGaussFiber p) (f : TateDisk p) :
    calibratedSeminorm (G := ℤ ×ₗ ℤ) (fiberValuation p x) (scalar p) nnNormHom (pUnit p)
      (fiberValuation_pUnit p x) (fiberValuation_balls_open p x) (scalar_p_nilpotent p) f =
      ‖f‖₊ := by
  rcases x with ⟨none | P⟩
  · exact calibratedSeminorm_vInf p f
  · by_cases hP : P.asIdeal = ⊥
    · exact (calibratedSeminorm_congr p (fiberValuation_some_bot p hP) _
        (gaussRefinement_pUnit p (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p)) _
        (gaussRefinement_balls_open p (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p)) f).trans
        (calibratedSeminorm_gaussRefinement p (trivialPolyAddVal p)
          (trivialPolyAddVal_top_iff p) f)
    · exact (calibratedSeminorm_congr p (fiberValuation_some_ne_bot p hP) _
        (gaussRefinement_pUnit p (primeAddVal p (primeGen_irreducible p hP))
          (primeAddVal_top_iff p (primeGen_irreducible p hP))) _
        (gaussRefinement_balls_open p (primeAddVal p (primeGen_irreducible p hP))
          (primeAddVal_top_iff p (primeGen_irreducible p hP))) f).trans
        (calibratedSeminorm_gaussRefinement p (primeAddVal p (primeGen_irreducible p hP))
          (primeAddVal_top_iff p (primeGen_irreducible p hP)) f)

theorem some_ne_inf (P : PrimeSpectrum (Polynomial (ZMod p))) :
    (⟨some P⟩ : RawGaussFiber p) ≠ infPoint p := by
  intro h
  have := congrArg RawGaussFiber.toOption h
  simp [infPoint] at this

/-- A point of `RawGaussFiber p` is bounded on `A°` iff it is not `infPoint p`. -/
theorem fiberValuation_powerBounded_iff (x : RawGaussFiber p) :
    (∀ f ∈ powerBoundedSubring p, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ fiberValuation p x f) ↔
      x ≠ infPoint p := by
  rcases x with ⟨none | P⟩
  · constructor
    · intro h _; exact vInf_not_bounded_on_powerBounded p h
    · intro h; exact False.elim (h rfl)
  · constructor
    · intro _; exact some_ne_inf p P
    · intro _
      by_cases hP : P.asIdeal = ⊥
      · rw [fiberValuation_some_bot p hP]
        exact vEta_bounded_on_powerBounded p
      · rw [fiberValuation_some_ne_bot p hP]
        exact vPrime_bounded_on_powerBounded p (primeGen_irreducible p hP)

private theorem liftPoly_ne_zero {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    ((liftPoly p P : powerBoundedSubring p) : TateDisk p) ≠ 0 := by
  intro h0
  apply hP
  rw [← reduce_liftPoly p P]
  have hlt : ‖((liftPoly p P : powerBoundedSubring p) : TateDisk p)‖ < 1 := by
    rw [h0, norm_zero]; norm_num
  exact (reduce_eq_zero_iff p (liftPoly p P)).mpr hlt

private theorem gaussInt_liftPoly {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    gaussInt p (liftPoly p P : TateDisk p) = 0 := by
  have hnot_lt : ¬ ‖((liftPoly p P : powerBoundedSubring p) : TateDisk p)‖ < 1 := by
    intro hlt
    exact hP (reduce_liftPoly p P ▸ (reduce_eq_zero_iff p (liftPoly p P)).mpr hlt)
  have h1 : ‖((liftPoly p P : powerBoundedSubring p) : TateDisk p)‖ = 1 :=
    le_antisymm (liftPoly p P).property (not_lt.mp hnot_lt)
  apply gaussInt_unique
  rw [h1]
  simp

private theorem resPoly_liftPoly {P : Polynomial (ZMod p)} (hP : P ≠ 0) :
    resPoly p (liftPoly_ne_zero p hP) = P := by
  have hnorm : normalize p (liftPoly_ne_zero p hP) = liftPoly p P := by
    apply Subtype.ext
    change scalar p ((p : ℚ_[p]) ^ (-gaussInt p (liftPoly p P : TateDisk p))) *
      (liftPoly p P : TateDisk p) = (liftPoly p P : TateDisk p)
    rw [gaussInt_liftPoly p hP, neg_zero, zpow_zero, map_one, one_mul]
  rw [resPoly, hnorm, reduce_liftPoly]

private theorem vPrime_liftPoly_eq_zero_iff {h P : Polynomial (ZMod p)}
    (hh : Irreducible h) (hP : P ≠ 0) :
    vPrime p hh (liftPoly p P : TateDisk p) = 0 ↔ ¬ h ∣ P := by
  obtain ⟨hval, hhval, heq⟩ :=
    gaussRefinement_of_ne_zero p (primeAddVal p hh) (primeAddVal_top_iff p hh)
      (liftPoly_ne_zero p hP)
  change vPrime p hh _ = _ at heq
  rw [heq, gaussInt_liftPoly p hP, resPoly_liftPoly p hP] at *
  rw [← primeAddVal_eq_zero_iff p hh hP, ← hhval]
  constructor
  · intro h0
    have hpair : toLex ((0 : ℤ), hval) = toLex ((0 : ℤ), (0 : ℤ)) := WithTop.coe_injective h0
    have hval0 : hval = 0 := congrArg (fun z : ℤ ×ₗ ℤ => (ofLex z).2) hpair
    rw [hval0]; rfl
  · intro h0
    have hval0 : hval = 0 := WithTop.coe_injective h0
    rw [hval0]; rfl

/-- Distinct points of `RawGaussFiber p` yield pairwise inequivalent valuations. -/
theorem fiberValuation_isEquiv_iff (x y : RawGaussFiber p) :
    (fiberValuation p x).IsEquiv (fiberValuation p y) ↔ x = y := by
  constructor
  · intro heq
    rcases x with ⟨none | P⟩
    · rcases y with ⟨none | Q⟩
      · rfl
      · exfalso
        have hb : ∀ f ∈ powerBoundedSubring p,
            (0 : WithTop (ℤ ×ₗ ℤ)) ≤ fiberValuation p ⟨some Q⟩ f :=
          (fiberValuation_powerBounded_iff p ⟨some Q⟩).mpr (some_ne_inf p Q)
        exact (vInf_equiv_not_bounded p (fiberValuation p ⟨some Q⟩) heq.symm).2 hb
    · rcases y with ⟨none | Q⟩
      · exfalso
        have hb : ∀ f ∈ powerBoundedSubring p,
            (0 : WithTop (ℤ ×ₗ ℤ)) ≤ fiberValuation p ⟨some P⟩ f :=
          (fiberValuation_powerBounded_iff p ⟨some P⟩).mpr (some_ne_inf p P)
        exact (vInf_equiv_not_bounded p (fiberValuation p ⟨some P⟩) heq).2 hb
      · apply RawGaussFiber.ext
        change some P = some Q
        congr 1
        by_cases hP : P.asIdeal = ⊥
        · by_cases hQ : Q.asIdeal = ⊥
          · exact PrimeSpectrum.ext (hP.trans hQ.symm)
          · exfalso
            rw [fiberValuation_some_bot p hP, fiberValuation_some_ne_bot p hQ, isEquiv_iff_le] at heq
            let q := primeGen p hQ
            have hq : Irreducible q := primeGen_irreducible p hQ
            have h1 : vEta p (liftPoly p q : TateDisk p) ≤ vEta p 1 := by
              rw [vEta_of_ne_zero p (liftPoly_ne_zero p hq.ne_zero),
                vEta_of_ne_zero p one_ne_zero, gaussInt_liftPoly p hq.ne_zero, gaussInt_one]
            have h2 : vPrime p hq (liftPoly p q : TateDisk p) ≤ vPrime p hq 1 := (heq _ 1).mp h1
            have h3 : vPrime p hq (liftPoly p q : TateDisk p) = 0 :=
              le_antisymm (by simpa using h2)
                (vPrime_bounded_on_powerBounded p hq _ (liftPoly p q).property)
            exact ((vPrime_liftPoly_eq_zero_iff p hq hq.ne_zero).mp h3) (dvd_refl q)
        · by_cases hQ : Q.asIdeal = ⊥
          · exfalso
            rw [fiberValuation_some_ne_bot p hP, fiberValuation_some_bot p hQ, isEquiv_iff_le] at heq
            let h := primeGen p hP
            have hh : Irreducible h := primeGen_irreducible p hP
            have h1 : vEta p (liftPoly p h : TateDisk p) ≤ vEta p 1 := by
              rw [vEta_of_ne_zero p (liftPoly_ne_zero p hh.ne_zero),
                vEta_of_ne_zero p one_ne_zero, gaussInt_liftPoly p hh.ne_zero, gaussInt_one]
            have h2 : vPrime p hh (liftPoly p h : TateDisk p) ≤ vPrime p hh 1 := (heq _ 1).mpr h1
            have h3 : vPrime p hh (liftPoly p h : TateDisk p) = 0 :=
              le_antisymm (by simpa using h2)
                (vPrime_bounded_on_powerBounded p hh _ (liftPoly p h).property)
            exact ((vPrime_liftPoly_eq_zero_iff p hh hh.ne_zero).mp h3) (dvd_refl h)
          · rw [fiberValuation_some_ne_bot p hP, fiberValuation_some_ne_bot p hQ,
              isEquiv_iff_le] at heq
            let h := primeGen p hP
            let q := primeGen p hQ
            have hh : Irreducible h := primeGen_irreducible p hP
            have hq : Irreducible q := primeGen_irreducible p hQ
            have hdvd : q ∣ h := by
              by_contra hndvd
              have hq0 : vPrime p hq (liftPoly p h : TateDisk p) = 0 :=
                (vPrime_liftPoly_eq_zero_iff p hq hh.ne_zero).mpr hndvd
              have hq_le : vPrime p hq (liftPoly p h : TateDisk p) ≤ vPrime p hq 1 := by
                rw [hq0, (vPrime p hq).map_one]
              have hp_le : vPrime p hh (liftPoly p h : TateDisk p) ≤ vPrime p hh 1 :=
                (heq _ 1).mpr hq_le
              have hp0 : vPrime p hh (liftPoly p h : TateDisk p) = 0 :=
                le_antisymm (by simpa using hp_le)
                  (vPrime_bounded_on_powerBounded p hh _ (liftPoly p h).property)
              exact ((vPrime_liftPoly_eq_zero_iff p hh hh.ne_zero).mp hp0) (dvd_refl h)
            have hassoc : Associated q h := (hq.dvd_irreducible_iff_associated hh).mp hdvd
            apply PrimeSpectrum.ext
            rw [← span_primeGen p hP, ← span_primeGen p hQ]
            exact (Ideal.span_singleton_eq_span_singleton.mpr hassoc).symm
  · rintro rfl
    exact Valuation.IsEquiv.refl

/-! #### 4.3 Arbitrary-rank classification of all refinements of `η` -/

/-- Every trivial-support additive valuation `w` on `𝔽_p[T]` into an arbitrary ordered additive
abelian group `G` is equivalent to either `trivialPolyAddVal`, `primeAddVal hh` for an
irreducible `h`, or `degreeAddVal`. -/
theorem polyAddVal_classification {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (w : AddValuation (Polynomial (ZMod p)) (WithTop G))
    (hsupp : ∀ P, w P = ⊤ ↔ P = 0) :
    (∀ P Q, w P ≤ w Q ↔ trivialPolyAddVal p P ≤ trivialPolyAddVal p Q) ∨
    (∃ (h : Polynomial (ZMod p)) (hh : Irreducible h),
      ∀ A B, w A ≤ w B ↔ primeAddVal p hh A ≤ primeAddVal p hh B) ∨
    (∀ P Q, w P ≤ w Q ↔ degreeAddVal p P ≤ degreeAddVal p Q) := by
  by_cases hX : (0 : WithTop G) ≤ w Polynomial.X
  · -- Case 1: `0 ≤ w(T)`, so `w ≥ 0` on all of `𝔽_p[T]`.
    have hnonneg : ∀ P : Polynomial (ZMod p), (0 : WithTop G) ≤ w P := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P₁ P₂ ih₁ ih₂ =>
        exact (le_min ih₁ ih₂).trans (w.map_add P₁ P₂)
      | monomial n a =>
        by_cases ha : a = 0
        · simp [ha]
        · rw [← Polynomial.C_mul_X_pow_eq_monomial, w.map_mul, w.map_pow]
          have hC : w (Polynomial.C a) = 0 :=
            residueVal_unit_const p w (Units.mk0 a ha)
          rw [hC, zero_add]
          clear hC ha
          induction n with
          | zero => simp
          | succ n ih =>
            rw [succ_nsmul]
            exact add_nonneg ih hX
    let I : Ideal (Polynomial (ZMod p)) :=
      { carrier := {P | (0 : WithTop G) < w P}
        add_mem' := fun {a b} ha hb => lt_of_lt_of_le (lt_min ha hb) (w.map_add a b)
        zero_mem' := by simp
        smul_mem' := fun c {x} hx => by
          change (0 : WithTop G) < w (c * x)
          rw [w.map_mul]
          have hc := hnonneg c
          cases hwc : w c with
          | top => rw [top_add]; exact WithTop.coe_lt_top _
          | coe gc =>
            cases hwx : w x with
            | top => rw [add_top]; exact WithTop.coe_lt_top _
            | coe gx =>
              change (0 : WithTop G) < w x at hx
              rw [hwc] at hc
              rw [hwx] at hx
              change WithTop.some (0 : G) < WithTop.some gc + WithTop.some gx
              rw [← WithTop.coe_add, WithTop.coe_lt_coe]
              exact add_pos_of_nonneg_of_pos (WithTop.coe_le_coe.mp hc) (WithTop.coe_lt_coe.mp hx) }
    have hI_prime : I.IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : Polynomial (ZMod p)) ∈ I := htop ▸ Submodule.mem_top
        change (0 : WithTop G) < w 1 at h1
        rw [w.map_one] at h1
        exact lt_irrefl _ h1
      · intro a b hab
        change (0 : WithTop G) < w (a * b) at hab
        rw [w.map_mul] at hab
        by_contra hnor
        push Not at hnor
        have ha0 : w a = 0 := le_antisymm (not_lt.mp hnor.1) (hnonneg a)
        have hb0 : w b = 0 := le_antisymm (not_lt.mp hnor.2) (hnonneg b)
        rw [ha0, hb0, add_zero] at hab
        exact lt_irrefl _ hab
    let Pspec : PrimeSpectrum (Polynomial (ZMod p)) := ⟨I, hI_prime⟩
    by_cases hIbot : Pspec.asIdeal = ⊥
    · left
      have hzero : ∀ P : Polynomial (ZMod p), P ≠ 0 → w P = 0 := by
        intro P hP
        apply le_antisymm _ (hnonneg P)
        by_contra hgt
        rw [not_le] at hgt
        have hmem : P ∈ Pspec.asIdeal := hgt
        rw [hIbot, Ideal.mem_bot] at hmem
        exact hP hmem
      intro P Q
      by_cases hP : P = 0
      · subst hP
        simp only [w.map_zero, AddValuation.map_zero, top_le_iff, hsupp, trivialPolyAddVal_top_iff]
      by_cases hQ : Q = 0
      · subst hQ; simp
      rw [hzero P hP, hzero Q hQ, trivialPolyAddVal_of_ne_zero p hP,
        trivialPolyAddVal_of_ne_zero p hQ]
      simp
    · right; left
      let h := primeGen p hIbot
      have hh : Irreducible h := primeGen_irreducible p hIbot
      refine ⟨h, hh, ?_⟩
      have hprime : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.mp hh
      have hh_mem : h ∈ I := by
        change h ∈ Pspec.asIdeal
        rw [← span_primeGen p hIbot]
        exact Ideal.subset_span (Set.mem_singleton h)
      have hwh_pos : (0 : WithTop G) < w h := hh_mem
      obtain ⟨gh, hgh⟩ := WithTop.ne_top_iff_exists.mp (fun ht => hh.ne_zero ((hsupp h).mp ht))
      have hgh_pos : 0 < gh := by
        rw [← hgh] at hwh_pos
        exact WithTop.coe_lt_coe.mp hwh_pos
      have hw_eq_mult : ∀ A : Polynomial (ZMod p), A ≠ 0 →
          ∃ k : ℕ, primeAddVal p hh A = WithTop.some (k : ℤ) ∧ w A = WithTop.some (k • gh) := by
        intro A hA
        have hfin : FiniteMultiplicity h A :=
          FiniteMultiplicity.of_not_isUnit hprime.not_isUnit hA
        let k := multiplicity h A
        have hk_em : emultiplicity h A = k := hfin.emultiplicity_eq_multiplicity
        have hdvd : h ^ k ∣ A := pow_multiplicity_dvd h A
        obtain ⟨Q, hQ⟩ := hdvd
        have hndvd : ¬ h ∣ Q := by
          intro hq
          obtain ⟨R, hR⟩ := hq
          have hpow : h ^ (k + 1) ∣ A := ⟨R, by rw [hQ, hR, pow_succ]; ring⟩
          exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self k) hpow
        have hQ_notI : Q ∉ Pspec.asIdeal := by
          rw [← span_primeGen p hIbot, Ideal.mem_span_singleton]
          exact hndvd
        have hwQ : w Q = 0 := le_antisymm (not_lt.mp hQ_notI) (hnonneg Q)
        refine ⟨k, ?_, ?_⟩
        · rw [primeAddVal_apply, hk_em]
        · rw [hQ, w.map_mul, w.map_pow, ← hgh, hwQ, add_zero, ← WithTop.coe_nsmul]
      intro A B
      by_cases hA : A = 0
      · subst hA
        simp only [w.map_zero, AddValuation.map_zero, top_le_iff, hsupp, primeAddVal_top_iff]
      by_cases hB : B = 0
      · subst hB; simp
      obtain ⟨kA, hpA, hwA⟩ := hw_eq_mult A hA
      obtain ⟨kB, hpB, hwB⟩ := hw_eq_mult B hB
      rw [hpA, hpB, hwA, hwB, WithTop.coe_le_coe, WithTop.coe_le_coe, Int.ofNat_le]
      constructor
      · intro hle
        by_contra hgt
        rw [not_le] at hgt
        have hstrict : kB • gh < kA • gh := by
          have : kB + (kA - kB) = kA := by omega
          rw [← this, add_nsmul]
          exact lt_add_of_pos_right _ (nsmul_pos hgh_pos (by omega))
        exact hstrict.not_ge hle
      · intro hle
        have : kA + (kB - kA) = kB := by omega
        rw [← this, add_nsmul]
        exact le_add_of_nonneg_right (nsmul_nonneg hgh_pos.le _)
  · -- Case 2: `w(T) < 0`, so `w(P) = deg(P) • gX` where `gX = w(T) < 0`.
    right; right
    rw [not_le] at hX
    obtain ⟨gX, hgX⟩ :=
      WithTop.ne_top_iff_exists.mp (fun ht => Polynomial.X_ne_zero ((hsupp _).mp ht))
    have hgX_neg : gX < 0 := by
      rw [← hgX] at hX
      exact WithTop.coe_lt_coe.mp hX
    have hw_deg : ∀ d : ℕ, ∀ P : Polynomial (ZMod p), P ≠ 0 → P.natDegree = d →
        w P = WithTop.some (d • gX) := by
      intro d
      induction d using Nat.strongRecOn with
      | ind d ih =>
        intro P hP hd
        have hdecomp : P = Polynomial.C P.leadingCoeff * Polynomial.X ^ d + P.eraseLead := by
          rw [← hd, Polynomial.C_mul_X_pow_eq_monomial, add_comm,
            Polynomial.eraseLead_add_monomial_natDegree_leadingCoeff]
        have hlead : w (Polynomial.C P.leadingCoeff * Polynomial.X ^ d) = WithTop.some (d • gX) := by
          have hC : w (Polynomial.C P.leadingCoeff) = 0 :=
            residueVal_unit_const p w
              (Units.mk0 P.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hP))
          rw [w.map_mul, w.map_pow, hC, zero_add, ← hgX, ← WithTop.coe_nsmul]
        by_cases herase : P.eraseLead = 0
        · rw [hdecomp, herase, add_zero, hlead]
        · have hlt_deg : P.eraseLead.natDegree < d := by
            rcases Polynomial.eraseLead_natDegree_lt_or_eraseLead_eq_zero P with hlt | h0
            · exact hd ▸ hlt
            · exact absurd h0 herase
          have hwe := ih P.eraseLead.natDegree hlt_deg P.eraseLead herase rfl
          have hlt_val : w (Polynomial.C P.leadingCoeff * Polynomial.X ^ d) < w P.eraseLead := by
            rw [hlead, hwe, WithTop.coe_lt_coe]
            have hdiff : P.eraseLead.natDegree + (d - P.eraseLead.natDegree) = d := by omega
            rw [← hdiff, add_nsmul]
            exact add_lt_of_neg_right _ (nsmul_neg hgX_neg (by omega))
          rw [hdecomp, w.map_add_eq_of_lt_left hlt_val, hlead]
    intro P Q
    by_cases hP : P = 0
    · subst hP
      simp only [w.map_zero, AddValuation.map_zero, top_le_iff, hsupp, degreeAddVal_top_iff]
    by_cases hQ : Q = 0
    · subst hQ; simp
    rw [hw_deg P.natDegree P hP rfl, hw_deg Q.natDegree Q hQ rfl,
      degreeAddVal_of_ne_zero p hP, degreeAddVal_of_ne_zero p hQ,
      WithTop.coe_le_coe, WithTop.coe_le_coe, neg_le_neg_iff, Int.ofNat_le]
    constructor
    · intro hle
      by_contra hgt
      rw [not_le] at hgt
      have hdiff : P.natDegree + (Q.natDegree - P.natDegree) = Q.natDegree := by omega
      have hstrict : Q.natDegree • gX < P.natDegree • gX := by
        rw [← hdiff, add_nsmul]
        exact add_lt_of_neg_right _ (nsmul_neg hgX_neg (by omega))
      exact hstrict.not_ge hle
    · intro hle
      have hdiff : Q.natDegree + (P.natDegree - Q.natDegree) = P.natDegree := by omega
      rw [← hdiff, add_nsmul]
      exact add_le_of_nonpos_right (nsmul_nonpos hgX_neg.le _)

/-- **Complete arbitrary-rank classification of refinements of `η`** (`#4075#issuecomment-8042872912`):
Every additive valuation `w : AddValuation (TateDisk p) (WithTop G)` into an arbitrary ordered
additive abelian group `G` that specializes from the rank-1 Gauss valuation `η` is equivalent to
a unique `fiberValuation p x` (`x : RawGaussFiber p`), and `w` is bounded on `A°` iff
`x ≠ infPoint p`. -/
theorem existsUnique_fiberValuation_isEquiv {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (w : AddValuation (TateDisk p) (WithTop G))
    (hsupp : ∀ f, w f = ⊤ ↔ f = 0)
    (href : ∀ f g, w f ≤ w g → gaussAddVal p f ≤ gaussAddVal p g) :
    ∃! x : RawGaussFiber p, w.IsEquiv (fiberValuation p x) := by
  have hw_lt : ∀ {f g : TateDisk p}, gaussAddVal p f < gaussAddVal p g → w f < w g := by
    intro f g hlt
    by_contra hge
    rw [not_lt] at hge
    exact hlt.not_ge (href g f hge)
  have hw_red_eq : ∀ {f g : powerBoundedSubring p},
      reduce p f = reduce p g → reduce p f ≠ 0 → w f = w g := by
    intro f g hfg hne
    have hf_norm : ‖(f : TateDisk p)‖ = 1 :=
      le_antisymm f.property (not_lt.mp (fun h => hne ((reduce_eq_zero_iff p f).mpr h)))
    have hdiff_lt : ‖(g : TateDisk p) - (f : TateDisk p)‖ < 1 := by
      have h0 : reduce p (g - f) = 0 := by rw [map_sub, hfg, sub_self]
      exact (reduce_eq_zero_iff p (g - f)).mp h0
    have hlt_g : gaussAddVal p (f : TateDisk p) < gaussAddVal p ((g : TateDisk p) - f) := by
      by_cases hd0 : (g : TateDisk p) - f = 0
      · rw [hd0, (gaussAddVal p).map_zero]
        have hf0 : (f : TateDisk p) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at hf_norm; norm_num at hf_norm
        rw [gaussAddVal_of_ne_zero p hf0]
        exact WithTop.coe_lt_top _
      · rw [lt_iff_not_ge, gaussAddVal_le_iff_norm_ge, hf_norm]
        exact not_le.mpr hdiff_lt
    have hw_diff : w (f : TateDisk p) < w ((g : TateDisk p) - f) := hw_lt hlt_g
    have hadd := w.map_add_eq_of_lt_left hw_diff
    have hfg_rew : (f : TateDisk p) + ((g : TateDisk p) - f) = g := by ring
    rw [hfg_rew] at hadd
    exact hadd.symm
  let wResFun : Polynomial (ZMod p) → WithTop G :=
    fun P => @ite _ (P = 0) (Classical.propDecidable _) ⊤ (w (liftPoly p P : TateDisk p))
  have hwRes_of_ne : ∀ {P : Polynomial (ZMod p)}, P ≠ 0 →
      wResFun P = w (liftPoly p P : TateDisk p) := fun hP => ite_eq_right hP
  have hwRes_reduce : ∀ (f : powerBoundedSubring p), reduce p f ≠ 0 →
      wResFun (reduce p f) = w (f : TateDisk p) := by
    intro f hf
    rw [hwRes_of_ne hf]
    exact hw_red_eq (reduce_liftPoly p (reduce p f)) (by rw [reduce_liftPoly]; exact hf)
  let wRes : AddValuation (Polynomial (ZMod p)) (WithTop G) :=
    AddValuation.of wResFun
      (by simp [wResFun])
      (by
        rw [hwRes_of_ne one_ne_zero]
        have h1 : reduce p (1 : powerBoundedSubring p) = 1 := map_one _
        rw [← w.map_one]
        exact hw_red_eq (f := liftPoly p 1) (g := 1) (by rw [reduce_liftPoly, h1])
          (by rw [reduce_liftPoly]; exact one_ne_zero))
      (by
        intro P Q
        by_cases hP : P = 0
        · subst hP; rw [zero_add]; exact min_le_right _ _
        by_cases hQ : Q = 0
        · subst hQ; rw [add_zero]; exact min_le_left _ _
        by_cases hPQ : P + Q = 0
        · simp [wResFun, hPQ]
        rw [hwRes_of_ne hP, hwRes_of_ne hQ, hwRes_of_ne hPQ]
        have heq := hw_red_eq (f := liftPoly p (P + Q)) (g := liftPoly p P + liftPoly p Q)
          (by rw [reduce_liftPoly, map_add, reduce_liftPoly, reduce_liftPoly])
          (by rw [reduce_liftPoly]; exact hPQ)
        rw [heq]
        exact w.map_add (liftPoly p P : TateDisk p) (liftPoly p Q : TateDisk p))
      (by
        intro P Q
        by_cases hP : P = 0
        · simp [wResFun, hP]
        by_cases hQ : Q = 0
        · simp [wResFun, hQ]
        have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
        rw [hwRes_of_ne hP, hwRes_of_ne hQ, hwRes_of_ne hPQ]
        have heq := hw_red_eq (f := liftPoly p (P * Q)) (g := liftPoly p P * liftPoly p Q)
          (by rw [reduce_liftPoly, map_mul, reduce_liftPoly, reduce_liftPoly])
          (by rw [reduce_liftPoly]; exact hPQ)
        rw [heq]
        exact w.map_mul (liftPoly p P : TateDisk p) (liftPoly p Q : TateDisk p))
  have hwRes_supp : ∀ P, wRes P = ⊤ ↔ P = 0 := by
    intro P
    by_cases hP : P = 0
    · simp [hP]
    · change wResFun P = ⊤ ↔ P = 0
      rw [hwRes_of_ne hP, hsupp]
      exact ⟨fun h => absurd h (liftPoly_ne_zero p hP), fun h => absurd h hP⟩
  have hw_decomp : ∀ {f : TateDisk p} (hf : f ≠ 0),
      w f = w (scalar p ((p : ℚ_[p]) ^ gaussInt p f)) + wRes (resPoly p hf) := by
    intro f hf
    have hres : wRes (resPoly p hf) = w (normalize p hf : TateDisk p) :=
      hwRes_reduce (normalize p hf) (resPoly_ne_zero p hf)
    rw [hres, ← w.map_mul]
    congr 1
    change f = scalar p ((p : ℚ_[p]) ^ gaussInt p f) *
      (scalar p ((p : ℚ_[p]) ^ (-gaussInt p f)) * f)
    rw [← mul_assoc, ← map_mul, ← zpow_add₀ (p_ne_zero_padic p), add_neg_cancel, zpow_zero,
      map_one, one_mul]
  have hcomp_of_poly : ∀ (w' : AddValuation (Polynomial (ZMod p)) (WithTop ℤ))
      (hw' : ∀ P, w' P = ⊤ ↔ P = 0)
      (heq_poly : ∀ P Q, wRes P ≤ wRes Q ↔ w' P ≤ w' Q),
      w.IsEquiv (gaussRefinement p w' hw') := by
    intro w' hw' heq_poly
    rw [isEquiv_iff_le]
    intro a b
    by_cases ha : a = 0
    · subst ha
      simp only [w.map_zero, AddValuation.map_zero, top_le_iff, hsupp, gaussRefinement_top_iff]
    by_cases hb : b = 0
    · subst hb; simp
    obtain ⟨hva, hhva, heqa⟩ := gaussRefinement_of_ne_zero p w' hw' ha
    obtain ⟨hvb, hhvb, heqb⟩ := gaussRefinement_of_ne_zero p w' hw' hb
    rw [heqa, heqb, WithTop.coe_le_coe, Prod.Lex.le_iff]
    rcases lt_trichotomy (gaussInt p a) (gaussInt p b) with hlt | heq | hgt
    · have hwlt : w a < w b := hw_lt (by
        rw [gaussAddVal_of_ne_zero p ha, gaussAddVal_of_ne_zero p hb, WithTop.coe_lt_coe]; exact hlt)
      exact ⟨fun _ => Or.inl hlt, fun _ => hwlt.le⟩
    · have hp_fin : w (scalar p ((p : ℚ_[p]) ^ gaussInt p a)) ≠ ⊤ := by
        intro ht
        exact scalar_ne_zero p (zpow_ne_zero _ (p_ne_zero_padic p)) ((hsupp _).mp ht)
      obtain ⟨gp, hgp⟩ := WithTop.ne_top_iff_exists.mp hp_fin
      obtain ⟨gra, hgra⟩ := WithTop.ne_top_iff_exists.mp
        (fun h => resPoly_ne_zero p ha ((hwRes_supp _).mp h))
      obtain ⟨grb, hgrb⟩ := WithTop.ne_top_iff_exists.mp
        (fun h => resPoly_ne_zero p hb ((hwRes_supp _).mp h))
      have hwa : w a = WithTop.some (gp + gra) := by
        rw [hw_decomp ha, ← hgp, ← hgra, ← WithTop.coe_add]
      have hwb : w b = WithTop.some (gp + grb) := by
        rw [hw_decomp hb, ← heq, ← hgp, ← hgrb, ← WithTop.coe_add]
      rw [hwa, hwb, WithTop.coe_le_coe, add_le_add_iff_left]
      have hpoly := heq_poly (resPoly p ha) (resPoly p hb)
      rw [← hgra, ← hgrb, ← hhva, ← hhvb, WithTop.coe_le_coe, WithTop.coe_le_coe] at hpoly
      rw [hpoly]
      exact ⟨fun h => Or.inr ⟨heq, h⟩,
        fun h => by rcases h with hlt | ⟨_, hle⟩; exact absurd heq (ne_of_lt hlt); exact hle⟩
    · have hwgt : w b < w a := hw_lt (by
        rw [gaussAddVal_of_ne_zero p hb, gaussAddVal_of_ne_zero p ha, WithTop.coe_lt_coe]; exact hgt)
      constructor
      · intro hle; exact absurd hle hwgt.not_ge
      · rintro (hlt | ⟨heq, _⟩)
        · exact absurd hgt hlt.not_gt
        · exact absurd heq (ne_of_gt hgt)
  have hex : ∃ x : RawGaussFiber p, w.IsEquiv (fiberValuation p x) := by
    rcases polyAddVal_classification p wRes hwRes_supp with htriv | ⟨h, hh, hprime⟩ | hdeg
    · refine ⟨etaPoint p, ?_⟩
      rw [fiberValuation_eta]
      exact hcomp_of_poly (trivialPolyAddVal p) (trivialPolyAddVal_top_iff p) htriv
    · refine ⟨closedPoint p hh, ?_⟩
      exact (hcomp_of_poly (primeAddVal p hh) (primeAddVal_top_iff p hh) hprime).trans
        (fiberValuation_closedPoint_isEquiv p hh).symm
    · refine ⟨infPoint p, ?_⟩
      rw [fiberValuation_inf]
      exact hcomp_of_poly (degreeAddVal p) (degreeAddVal_top_iff p) hdeg
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, hx, fun y hy => ?_⟩
  exact (fiberValuation_isEquiv_iff p y x).mp (hy.symm.trans hx)

theorem powerBounded_iff_ne_inf_of_isEquiv {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (w : AddValuation (TateDisk p) (WithTop G))
    {x : RawGaussFiber p} (hx : w.IsEquiv (fiberValuation p x)) :
    (∀ f ∈ powerBoundedSubring p, (0 : WithTop G) ≤ w f) ↔ x ≠ infPoint p := by
  rw [← fiberValuation_powerBounded_iff p x]
  have heq := (isEquiv_iff_le w (fiberValuation p x)).mp hx
  constructor
  · intro hw f hf
    rw [← (fiberValuation p x).map_one]
    exact (heq 1 f).mp (by simpa [w.map_one] using hw f hf)
  · intro hfx f hf
    rw [← w.map_one]
    exact (heq 1 f).mpr (by simpa [(fiberValuation p x).map_one] using hfx f hf)

/-! #### 4.4 Rational comparison topology on `RawGaussFiber p` and `BoundedGaussFiber p` -/

/-- Equip `RawGaussFiber p` with the Book's exact rational comparison topology. -/
instance : TopologicalSpace (RawGaussFiber p) :=
  rationalTopology (fiberValuation p)

/-- The bounded (`Spa(A, A°)`) sub-fiber `{x ∈ RawGaussFiber p | ∀ f ∈ A°, 0 ≤ v_x(f)}`,
with the subspace topology inherited from `RawGaussFiber p`. -/
abbrev BoundedGaussFiber :=
  {x : RawGaussFiber p // ∀ f ∈ powerBoundedSubring p, (0 : WithTop (ℤ ×ₗ ℤ)) ≤ fiberValuation p x f}

/-- The generic (rank-1 Gauss) point `η` viewed in `BoundedGaussFiber p`. -/
@[expose] def etaBounded : BoundedGaussFiber p :=
  ⟨etaPoint p, (fiberValuation_powerBounded_iff p (etaPoint p)).mpr (some_ne_inf p ⊥)⟩

/-- Every point of `RawGaussFiber p` specializes from `etaPoint p`. -/
theorem etaPoint_specializes (x : RawGaussFiber p) : etaPoint p ⤳ x := by
  have hpi : ∀ z : RawGaussFiber p,
      fiberValuation p z (Units.map (scalar p).toMonoidHom (pUnit p) : TateDisk p) =
        WithTop.some lexUnit :=
    fun z => fiberValuation_pUnit p z
  have hchar := specialize_iff_vertical (fiberValuation p)
    (Units.map (scalar p).toMonoidHom (pUnit p)) (fun _ => lexUnit) hpi
    (fun _ => lexUnit_pos) (fun _ => lexUnit_cofinal) (etaPoint p) x
  apply hchar.mpr
  refine ⟨fun f => (fiberValuation_top_iff p _ f).trans (fiberValuation_top_iff p _ f).symm, ?_⟩
  intro a b hab
  rw [fiberValuation_eta]
  by_cases ha : a = 0
  · subst ha
    rw [(fiberValuation p x).map_zero, top_le_iff, fiberValuation_top_iff] at hab
    subst hab
    exact le_rfl
  by_cases hb : b = 0
  · subst hb; simp
  rw [vEta_of_ne_zero p ha, vEta_of_ne_zero p hb, WithTop.coe_le_coe, Prod.Lex.le_iff]
  have hm : gaussInt p a ≤ gaussInt p b := by
    have hnorm :=
      (calibratedSeminorm_comparison (G := ℤ ×ₗ ℤ) (fiberValuation p x) (scalar p) nnNormHom
        (pUnit p) (fiberValuation_pUnit p x) (fiberValuation_balls_open p x)
        (scalar_p_nilpotent p) (p_nnNorm_lt_one p) b a).mpr
        (normalizedAddValuation_mono_value (fiberValuation p x) _ _ hab)
    rw [fiberValuation_calibratedSeminorm p x b, fiberValuation_calibratedSeminorm p x a] at hnorm
    have hnorm' : ‖b‖ ≤ ‖a‖ := hnorm
    rw [norm_eq_zpow_neg_gaussInt p ha, norm_eq_zpow_neg_gaussInt p hb,
      zpow_le_zpow_iff_right₀ (one_lt_p_real p)] at hnorm'
    omega
  rcases lt_or_eq_of_le hm with hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, le_rfl⟩

/-- The specialization closure of `{η}` in `RawGaussFiber p` is the entire raw fiber. -/
theorem closure_eta_raw : closure ({etaPoint p} : Set (RawGaussFiber p)) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  exact specializes_iff_mem_closure.mp (etaPoint_specializes p x)

/-- The specialization closure of `{η}` in `BoundedGaussFiber p` is the entire bounded fiber. -/
theorem closure_eta_bounded :
    closure ({etaBounded p} : Set (BoundedGaussFiber p)) = Set.univ := by
  ext x
  simp only [mem_univ, iff_true]
  exact specializes_iff_mem_closure.mp
    ((Topology.IsInducing.induced (Subtype.val : BoundedGaussFiber p → RawGaussFiber p)).specializes_iff.mp
      (etaPoint_specializes p x.1))

/-- `RawGaussFiber p` is a `T0Space`. -/
instance : T0Space (RawGaussFiber p) := by
  rw [t0Space_iff_inseparable]
  intro x y hxy
  have hpi : ∀ z : RawGaussFiber p,
      fiberValuation p z (Units.map (scalar p).toMonoidHom (pUnit p) : TateDisk p) =
        WithTop.some lexUnit :=
    fun z => fiberValuation_pUnit p z
  have h1 := (specialize_iff_vertical (fiberValuation p)
    (Units.map (scalar p).toMonoidHom (pUnit p)) (fun _ => lexUnit) hpi
    (fun _ => lexUnit_pos) (fun _ => lexUnit_cofinal) x y).mp hxy.specializes
  have h2 := (specialize_iff_vertical (fiberValuation p)
    (Units.map (scalar p).toMonoidHom (pUnit p)) (fun _ => lexUnit) hpi
    (fun _ => lexUnit_pos) (fun _ => lexUnit_cofinal) y x).mp hxy.symm.specializes
  exact (fiberValuation_isEquiv_iff p x y).mp ((isEquiv_iff_le _ _).mpr (fun a b => ⟨h2.2 a b, h1.2 a b⟩))

/-- Every nonzero polynomial in `𝔽_p[T]` lies in only finitely many prime ideals. -/
private theorem finite_primeSpectrum_containing {f : Polynomial (ZMod p)} (hf : f ≠ 0) :
    {P : PrimeSpectrum (Polynomial (ZMod p)) | f ∈ P.asIdeal}.Finite := by
  classical
  let s : Finset (Polynomial (ZMod p)) := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  let mkSpec : {g // g ∈ s} → PrimeSpectrum (Polynomial (ZMod p)) := fun g =>
    have hprime : Prime g.1 :=
      UniqueFactorizationMonoid.prime_of_normalized_factor g.1 (Multiset.mem_toFinset.mp g.2)
    ⟨Ideal.span {g.1}, (Ideal.span_singleton_prime hprime.ne_zero).mpr hprime⟩
  refine (Set.finite_range mkSpec).subset ?_
  intro P hPf
  change f ∈ P.asIdeal at hPf
  have hPne : P.asIdeal ≠ ⊥ := by
    intro hbot
    rw [hbot, Ideal.mem_bot] at hPf
    exact hf hPf
  have hdvd : primeGen p hPne ∣ f := by
    rw [← Ideal.mem_span_singleton, span_primeGen p hPne]
    exact hPf
  obtain ⟨g, hg_mem, hg_assoc⟩ :=
    UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hf
      (primeGen_irreducible p hPne) hdvd
  refine ⟨⟨g, Multiset.mem_toFinset.mpr hg_mem⟩, ?_⟩
  apply PrimeSpectrum.ext
  change Ideal.span {g} = P.asIdeal
  rw [← span_primeGen p hPne]
  exact Ideal.span_singleton_eq_span_singleton.mpr hg_assoc.symm

/-- Complement of a single finite closed point `(h)` is a basic rational open `domain v (lift h) [1]`. -/
theorem domain_liftPoly_one_eq_compl {h : Polynomial (ZMod p)} (hh : Irreducible h) :
    domain (fiberValuation p) (liftPoly p h : TateDisk p) [1] =
      ({closedPoint p hh} : Set (RawGaussFiber p))ᶜ := by
  ext x
  simp only [domain, List.mem_singleton, forall_eq, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  have hl_ne : (liftPoly p h : TateDisk p) ≠ 0 := liftPoly_ne_zero p hh.ne_zero
  have hfin : fiberValuation p x (liftPoly p h : TateDisk p) ≠ ⊤ := by
    rw [Ne, fiberValuation_top_iff]; exact hl_ne
  rw [and_iff_right hfin, (fiberValuation p x).map_one]
  rcases x with ⟨none | P⟩
  · have hne : (⟨none⟩ : RawGaussFiber p) ≠ closedPoint p hh := (some_ne_inf p _).symm
    simp only [hne, not_false_eq_true, iff_true]
    change vInf p (liftPoly p h : TateDisk p) ≤ 0
    obtain ⟨hval, hhval, heq⟩ :=
      gaussRefinement_of_ne_zero p (degreeAddVal p) (degreeAddVal_top_iff p) hl_ne
    change vInf p _ = _ at heq
    rw [heq, gaussInt_liftPoly p hh.ne_zero, resPoly_liftPoly p hh.ne_zero,
      degreeAddVal_of_ne_zero p hh.ne_zero] at *
    have hv : hval = -(h.natDegree : ℤ) := WithTop.coe_injective hhval
    change WithTop.some (toLex ((0 : ℤ), hval)) ≤ WithTop.some (toLex ((0 : ℤ), (0 : ℤ)))
    rw [hv, WithTop.coe_le_coe, Prod.Lex.le_iff]
    exact Or.inr ⟨rfl, neg_nonpos.mpr (Int.natCast_nonneg _)⟩
  · by_cases hP : P.asIdeal = ⊥
    · have hne : (⟨some P⟩ : RawGaussFiber p) ≠ closedPoint p hh := by
        intro hEq
        have hPeq := Option.some.inj (congrArg RawGaussFiber.toOption hEq)
        have hspan : P.asIdeal = Ideal.span {h} := congrArg PrimeSpectrum.asIdeal hPeq
        rw [hP, eq_comm, Ideal.span_singleton_eq_bot] at hspan
        exact hh.ne_zero hspan
      simp only [hne, not_false_eq_true, iff_true]
      rw [fiberValuation_some_bot p hP, vEta_of_ne_zero p hl_ne, gaussInt_liftPoly p hh.ne_zero]
      exact le_rfl
    · rw [fiberValuation_some_ne_bot p hP]
      have hge := vPrime_bounded_on_powerBounded p (primeGen_irreducible p hP)
        (liftPoly p h : TateDisk p) (liftPoly p h).property
      have hiff0 : vPrime p (primeGen_irreducible p hP) (liftPoly p h : TateDisk p) ≤ 0 ↔
          vPrime p (primeGen_irreducible p hP) (liftPoly p h : TateDisk p) = 0 :=
        ⟨fun hle => le_antisymm hle hge, fun h0 => h0.le⟩
      rw [hiff0, vPrime_liftPoly_eq_zero_iff p (primeGen_irreducible p hP) hh.ne_zero]
      constructor
      · intro hndvd hEq
        have hPeq : P.asIdeal = Ideal.span {h} :=
          congrArg PrimeSpectrum.asIdeal (Option.some.inj (congrArg RawGaussFiber.toOption hEq))
        have hmem : h ∈ P.asIdeal := by rw [hPeq]; exact Ideal.subset_span (Set.mem_singleton h)
        rw [← span_primeGen p hP, Ideal.mem_span_singleton] at hmem
        exact hndvd hmem
      · intro hne hdvd
        apply hne
        have hassoc : Associated (primeGen p hP) h :=
          ((primeGen_irreducible p hP).dvd_irreducible_iff_associated hh).mp hdvd
        apply RawGaussFiber.ext
        change some P = some _
        congr 1
        apply PrimeSpectrum.ext
        change P.asIdeal = Ideal.span {h}
        rw [← span_primeGen p hP]
        exact Ideal.span_singleton_eq_span_singleton.mpr hassoc

/-- The unit-disk rational open `domain (fiberValuation p) 1 [1, T]` is precisely `{∞}ᶜ`,
equivalently the exact range of `BoundedGaussFiber p` in `RawGaussFiber p`. -/
theorem unitDiskDomain_eq_compl_inf :
    domain (fiberValuation p) 1 [1, coord p] = ({infPoint p} : Set (RawGaussFiber p))ᶜ := by
  ext x
  simp only [mem_compl_iff, mem_singleton_iff]
  constructor
  · intro hx hinf
    subst hinf
    exact not_mem_unitDiskDomain_vInf p (fiberValuation p) (by rw [fiberValuation_inf]) hx
  · intro hne
    exact mem_unitDiskDomain_of_powerBounded p (fiberValuation p)
      ((fiberValuation_powerBounded_iff p x).mpr hne)

theorem unitDiskDomain_eq_boundedFiber :
    domain (fiberValuation p) 1 [1, coord p] =
      Set.range (Subtype.val : BoundedGaussFiber p → RawGaussFiber p) := by
  rw [unitDiskDomain_eq_compl_inf]
  ext x
  simp only [mem_compl_iff, mem_singleton_iff, Set.mem_range, Subtype.exists, exists_prop,
    exists_eq_right]
  exact (fiberValuation_powerBounded_iff p x).symm

/-- **Exact characterization of open sets of `RawGaussFiber p`** in the rational comparison
topology: `U` is open iff `U = ∅` or (`η ∈ U` and `Uᶜ` is finite). -/
theorem isOpen_rawGaussFiber_iff (U : Set (RawGaussFiber p)) :
    IsOpen U ↔ U = ∅ ∨ (etaPoint p ∈ U ∧ Uᶜ.Finite) := by
  constructor
  · intro hU
    change TopologicalSpace.GenerateOpen (gens (fiberValuation p)) U at hU
    induction hU with
    | basic U hgen =>
      obtain ⟨d, bs, _, rfl⟩ := hgen
      by_cases hne : (domain (fiberValuation p) d bs).Nonempty
      · right
        obtain ⟨x₀, hx₀⟩ := hne
        have heta : etaPoint p ∈ domain (fiberValuation p) d bs := by
          have hspec := etaPoint_specializes p x₀
          have hd0 : d ≠ 0 := fun h0 => hx₀.1 (by rw [h0, (fiberValuation p x₀).map_zero])
          refine ⟨by rw [Ne, fiberValuation_top_iff]; exact hd0, fun b hb => ?_⟩
          have hpi : ∀ z : RawGaussFiber p,
              fiberValuation p z (Units.map (scalar p).toMonoidHom (pUnit p) : TateDisk p) =
                WithTop.some lexUnit := fun z => fiberValuation_pUnit p z
          have hvert := (specialize_iff_vertical (fiberValuation p)
            (Units.map (scalar p).toMonoidHom (pUnit p)) (fun _ => lexUnit) hpi
            (fun _ => lexUnit_pos) (fun _ => lexUnit_cofinal) (etaPoint p) x₀).mp hspec
          exact hvert.2 d b (hx₀.2 b hb)
        refine ⟨heta, ?_⟩
        have hd0 : d ≠ 0 := fun h0 => hx₀.1 (by rw [h0, (fiberValuation p x₀).map_zero])
        let emb : PrimeSpectrum (Polynomial (ZMod p)) → RawGaussFiber p := fun P => ⟨some P⟩
        have hsub : (domain (fiberValuation p) d bs)ᶜ ⊆
            {infPoint p} ∪ (emb '' {P : PrimeSpectrum (Polynomial (ZMod p)) | resPoly p hd0 ∈ P.asIdeal}) := by
          intro x hx
          rcases x with ⟨none | P⟩
          · exact Or.inl rfl
          · right
            refine ⟨P, ?_, rfl⟩
            by_cases hP : P.asIdeal = ⊥
            · exfalso
              have hPeta : (⟨some P⟩ : RawGaussFiber p) = etaPoint p := by
                apply RawGaussFiber.ext; change some P = some ⊥; congr 1; exact PrimeSpectrum.ext hP
              exact hx (hPeta ▸ heta)
            · have hvx := fiberValuation_some_ne_bot p hP
              have hfin : fiberValuation p ⟨some P⟩ d ≠ ⊤ := by
                rw [Ne, fiberValuation_top_iff]; exact hd0
              simp only [mem_compl_iff, domain, mem_ofPred_eq, not_and, not_forall] at hx
              obtain ⟨b, hbm, hnotle⟩ := hx hfin
              have hb0 : b ≠ 0 := by
                intro h0
                rw [h0, (fiberValuation p ⟨some P⟩).map_zero] at hnotle
                exact hnotle le_top
              have hmd_le : gaussInt p d ≤ gaussInt p b := by
                have hle := heta.2 b hbm
                rw [fiberValuation_eta, vEta_of_ne_zero p hd0, vEta_of_ne_zero p hb0,
                  WithTop.coe_le_coe, Prod.Lex.le_iff] at hle
                rcases hle with hlt | ⟨heq, _⟩
                · exact hlt.le
                · exact heq.le
              rw [hvx] at hnotle
              obtain ⟨vd, hvd, heqd⟩ :=
                gaussRefinement_of_ne_zero p (primeAddVal p (primeGen_irreducible p hP))
                  (primeAddVal_top_iff p (primeGen_irreducible p hP)) hd0
              obtain ⟨vb, hvb, heqb⟩ :=
                gaussRefinement_of_ne_zero p (primeAddVal p (primeGen_irreducible p hP))
                  (primeAddVal_top_iff p (primeGen_irreducible p hP)) hb0
              change vPrime p (primeGen_irreducible p hP) d = _ at heqd
              change vPrime p (primeGen_irreducible p hP) b = _ at heqb
              rw [heqd, heqb, WithTop.coe_le_coe, Prod.Lex.le_iff] at hnotle
              have hvd_ne0 : vd ≠ 0 := by
                intro hvd0
                apply hnotle
                rcases lt_or_eq_of_le hmd_le with hlt | heq
                · exact Or.inl hlt
                · refine Or.inr ⟨heq, ?_⟩
                  rw [hvd0]
                  have hvb_nn : (0 : WithTop ℤ) ≤ WithTop.some vb := by
                    rw [hvb]; exact primeAddVal_nonneg p _ _
                  exact WithTop.coe_le_coe.mp hvb_nn
              have hprime_ne0 : primeAddVal p (primeGen_irreducible p hP) (resPoly p hd0) ≠ 0 := by
                intro h0
                rw [h0] at hvd
                exact hvd_ne0 (WithTop.coe_injective hvd)
              have hdvd : primeGen p hP ∣ resPoly p hd0 := by
                by_contra hndvd
                exact hprime_ne0 ((primeAddVal_eq_zero_iff p (primeGen_irreducible p hP)
                  (resPoly_ne_zero p hd0)).mpr hndvd)
              change resPoly p hd0 ∈ P.asIdeal
              rw [← span_primeGen p hP, Ideal.mem_span_singleton]
              exact hdvd
        exact ((Set.finite_singleton (infPoint p)).union
          ((finite_primeSpectrum_containing p (resPoly_ne_zero p hd0)).image emb)).subset hsub
      · left
        exact Set.not_nonempty_iff_eq_empty.mp hne
    | univ =>
      right
      exact ⟨Set.mem_univ _, by simp⟩
    | inter U V _ _ ihU ihV =>
      rcases ihU with rfl | ⟨hU_eta, hU_fin⟩
      · left; simp
      rcases ihV with rfl | ⟨hV_eta, hV_fin⟩
      · left; simp
      right
      refine ⟨⟨hU_eta, hV_eta⟩, ?_⟩
      rw [Set.compl_inter]
      exact hU_fin.union hV_fin
    | sUnion S _ ih =>
      by_cases hne : (⋃₀ S).Nonempty
      · right
        obtain ⟨x, U, hUS, hxU⟩ := hne
        rcases ih U hUS with rfl | ⟨hU_eta, hU_fin⟩
        · exact False.elim hxU
        refine ⟨⟨U, hUS, hU_eta⟩, ?_⟩
        exact hU_fin.subset (Set.compl_subset_compl.mpr (Set.subset_sUnion_of_mem hUS))
      · left
        exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨heta, hfin⟩)
    · exact isOpen_empty
    · have hclosed_pt : ∀ x ∈ Uᶜ, IsOpen ({x}ᶜ : Set (RawGaussFiber p)) := by
        intro x hx
        rcases x with ⟨none | P⟩
        · change IsOpen ({infPoint p}ᶜ : Set (RawGaussFiber p))
          rw [← unitDiskDomain_eq_compl_inf]
          exact isOpen_domain (fiberValuation p) (unitDiskAdmits p)
        · have hPne : P.asIdeal ≠ ⊥ := by
            intro hbot
            have : (⟨some P⟩ : RawGaussFiber p) = etaPoint p := by
              apply RawGaussFiber.ext; change some P = some ⊥; congr 1; exact PrimeSpectrum.ext hbot
            exact hx (this ▸ heta)
          have hPeq : (⟨some P⟩ : RawGaussFiber p) = closedPoint p (primeGen_irreducible p hPne) := by
            apply RawGaussFiber.ext; change some P = some _; congr 1
            apply PrimeSpectrum.ext; exact (span_primeGen p hPne).symm
          rw [hPeq, ← domain_liftPoly_one_eq_compl p (primeGen_irreducible p hPne)]
          exact isOpen_domain (fiberValuation p) (admits_unit (e := (1 : (TateDisk p)ˣ)) (by simp))
      have hUeq : U = ⋂ x ∈ Uᶜ, ({x}ᶜ : Set (RawGaussFiber p)) := by
        ext y
        simp only [Set.mem_iInter, mem_compl_iff, mem_singleton_iff]
        constructor
        · intro hy x hx hyx; exact hx (hyx ▸ hy)
        · intro h; by_contra hy; exact h y hy rfl
      rw [hUeq]
      exact hfin.isOpen_biInter hclosed_pt

/-! #### 4.5 Exact homeomorphisms `BoundedGaussFiber p ≃ₜ |𝔸¹_{𝔽_p}|` and `RawGaussFiber p ≃ₜ |ℙ¹_{𝔽_p}|` -/

/-- Exact open-set characterization of `PrimeSpectrum (Polynomial (ZMod p))` (`|𝔸¹_{𝔽_p}|`). -/
theorem isOpen_affineLine_iff (U : Set (PrimeSpectrum (Polynomial (ZMod p)))) :
    IsOpen U ↔ U = ∅ ∨ ((⊥ : PrimeSpectrum (Polynomial (ZMod p))) ∈ U ∧ Uᶜ.Finite) := by
  constructor
  · intro hU
    by_cases hne : U.Nonempty
    · right
      obtain ⟨P₀, hP₀⟩ := hne
      obtain ⟨_, ⟨f, rfl⟩, hP₀f, hfU⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hU P₀ hP₀
      have hf0 : f ≠ 0 := by
        intro h0
        rw [h0] at hP₀f
        exact hP₀f (zero_mem _)
      have hbot_mem : (⊥ : PrimeSpectrum (Polynomial (ZMod p))) ∈ PrimeSpectrum.basicOpen f := by
        change f ∉ (⊥ : Ideal (Polynomial (ZMod p)))
        rw [Ideal.mem_bot]
        exact hf0
      refine ⟨hfU hbot_mem, ?_⟩
      have hsub : Uᶜ ⊆ (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial (ZMod p))))ᶜ :=
        Set.compl_subset_compl.mpr hfU
      have hcompl : (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum (Polynomial (ZMod p))))ᶜ =
          {P : PrimeSpectrum (Polynomial (ZMod p)) | f ∈ P.asIdeal} := by
        ext P; simp
      rw [hcompl] at hsub
      exact (finite_primeSpectrum_containing p hf0).subset hsub
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hne
  · rintro (rfl | ⟨hbot, hfin⟩)
    · exact isOpen_empty
    · have hclosed_pt : ∀ P ∈ Uᶜ, IsOpen ({P}ᶜ : Set (PrimeSpectrum (Polynomial (ZMod p)))) := by
        intro P hP
        have hPne : P.asIdeal ≠ ⊥ := by
          intro h0
          have hPbot : P = ⊥ := PrimeSpectrum.ext h0
          exact hP (hPbot ▸ hbot)
        have hbasic : ({P}ᶜ : Set (PrimeSpectrum (Polynomial (ZMod p)))) =
            PrimeSpectrum.basicOpen (primeGen p hPne) := by
          ext Q
          simp only [mem_compl_iff, mem_singleton_iff]
          change Q ≠ P ↔ primeGen p hPne ∉ Q.asIdeal
          constructor
          · intro hQP hmem
            apply hQP
            have hle : P.asIdeal ≤ Q.asIdeal := by
              rw [← span_primeGen p hPne, Ideal.span_singleton_le_iff_mem]
              exact hmem
            have hmax : P.asIdeal.IsMaximal :=
              (PrimeSpectrum.isPrime P).isMaximal hPne
            exact PrimeSpectrum.ext (hmax.eq_of_le Q.isPrime.ne_top hle).symm
          · intro hnotmem hEq
            subst hEq
            apply hnotmem
            rw [← span_primeGen p hPne]
            exact Ideal.subset_span (Set.mem_singleton _)
        rw [hbasic]
        exact PrimeSpectrum.isOpen_basicOpen
      have hUeq : U = ⋂ P ∈ Uᶜ, ({P}ᶜ : Set (PrimeSpectrum (Polynomial (ZMod p)))) := by
        ext Q
        simp only [Set.mem_iInter, mem_compl_iff, mem_singleton_iff]
        constructor
        · intro hQ P hP hQP; exact hP (hQP ▸ hQ)
        · intro h; by_contra hQ; exact h Q hQ rfl
      rw [hUeq]
      exact hfin.isOpen_biInter hclosed_pt

/-- **Exact `Spa(A, A°)` Gauss specialization closure homeomorphism**:
`closure {η}_{Spa} = BoundedGaussFiber p ≃ₜ |𝔸¹_{𝔽_p}| = PrimeSpectrum (Polynomial (ZMod p))`,
mapping `etaBounded p ↦ ⊥`. -/
@[expose] def boundedFiberHomeo :
    BoundedGaussFiber p ≃ₜ PrimeSpectrum (Polynomial (ZMod p)) where
  toFun x := match h : x.1.toOption with
    | none => False.elim (((fiberValuation_powerBounded_iff p x.1).mp x.2) (RawGaussFiber.ext h))
    | some P => P
  invFun P := ⟨⟨some P⟩, (fiberValuation_powerBounded_iff p ⟨some P⟩).mpr (some_ne_inf p P)⟩
  left_inv x := by
    apply Subtype.ext
    apply RawGaussFiber.ext
    rcases x with ⟨⟨none | P⟩, hx⟩
    · exact False.elim (((fiberValuation_powerBounded_iff p ⟨none⟩).mp hx) rfl)
    · rfl
  right_inv P := rfl
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_affineLine_iff] at hU
    rw [isOpen_induced_iff]
    rcases hU with rfl | ⟨hbot, hfin⟩
    · exact ⟨∅, isOpen_empty, by ext x; simp⟩
    · let emb : PrimeSpectrum (Polynomial (ZMod p)) → RawGaussFiber p := fun P => ⟨some P⟩
      refine ⟨emb '' U, ?_, ?_⟩
      · rw [isOpen_rawGaussFiber_iff]
        right
        refine ⟨⟨⊥, hbot, rfl⟩, ?_⟩
        have hcompl : (emb '' U : Set (RawGaussFiber p))ᶜ =
            {infPoint p} ∪ emb '' Uᶜ := by
          ext x
          rcases x with ⟨none | P⟩
          · simp [infPoint, emb]
          · simp [infPoint, emb]
        rw [hcompl]
        exact (Set.finite_singleton _).union (hfin.image emb)
      · ext x
        rcases x with ⟨⟨none | P⟩, hx⟩
        · exact False.elim (((fiberValuation_powerBounded_iff p ⟨none⟩).mp hx) rfl)
        · simp [emb]
  continuous_invFun := by
    rw [continuous_induced_rng, continuous_def]
    intro U hU
    rw [isOpen_rawGaussFiber_iff] at hU
    rw [isOpen_affineLine_iff]
    rcases hU with rfl | ⟨heta, hfin⟩
    · left; simp
    · right
      refine ⟨heta, ?_⟩
      let emb : PrimeSpectrum (Polynomial (ZMod p)) → RawGaussFiber p := fun P => ⟨some P⟩
      have hemb_inj : Function.Injective emb := fun P Q h =>
        Option.some.inj (congrArg RawGaussFiber.toOption h)
      have hpre : (emb ⁻¹' U)ᶜ = emb ⁻¹' Uᶜ := rfl
      change (emb ⁻¹' U)ᶜ.Finite
      rw [hpre]
      exact hfin.preimage hemb_inj.injOn

@[simp]
theorem boundedFiberHomeo_eta :
    boundedFiberHomeo p (etaBounded p) = (⊥ : PrimeSpectrum (Polynomial (ZMod p))) := rfl

@[simp]
theorem boundedFiberHomeo_symm_bot :
    (boundedFiberHomeo p).symm (⊥ : PrimeSpectrum (Polynomial (ZMod p))) = etaBounded p := rfl

/-! #### Projective line `|ℙ¹_{𝔽_p}| = ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))` -/

/-- Scoped standard degree grading on `𝔽_p[X₀, X₁]` for `ProjectiveSpectrum`. -/
scoped instance projLineGradedAlgebra :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) :=
  MvPolynomial.gradedAlgebra

/-- The literal projective line `|ℙ¹_{𝔽_p}|` realized via Mathlib's `ProjectiveSpectrum` of the
degree-graded polynomial ring `𝔽_p[X₀, X₁]`. -/
abbrev ProjLine :=
  ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))

/-- Dehomogenization `𝔽_p[X₀, X₁] →+* 𝔽_p[T]` sending `X₀ ↦ 1` and `X₁ ↦ T`. -/
def dehom : MvPolynomial (Fin 2) (ZMod p) →+* Polynomial (ZMod p) :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 1 else Polynomial.X)

@[simp]
theorem dehom_X0 : dehom p (MvPolynomial.X (0 : Fin 2)) = 1 := by
  simp [dehom]

@[simp]
theorem dehom_X1 : dehom p (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
  simp [dehom]

@[simp]
theorem dehom_C (c : ZMod p) : dehom p (MvPolynomial.C c) = Polynomial.C c := by
  simp [dehom]

/-- Homogenization of `g ∈ 𝔽_p[T]` to a homogeneous polynomial of degree `d ≥ g.natDegree`. -/
def homogenize (d : ℕ) (g : Polynomial (ZMod p)) : MvPolynomial (Fin 2) (ZMod p) :=
  ∑ i ∈ g.support,
    MvPolynomial.C (g.coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
      (MvPolynomial.X (1 : Fin 2)) ^ i

private theorem fin2_weight (m : Fin 2 →₀ ℕ) : Finsupp.weight (1 : Fin 2 → ℕ) m = m 0 + m 1 := by
  simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem fin2_monomial_eq (m : Fin 2 →₀ ℕ) (c : ZMod p) :
    MvPolynomial.monomial m c =
      MvPolynomial.C c * (MvPolynomial.X (0 : Fin 2)) ^ (m 0) *
        (MvPolynomial.X (1 : Fin 2)) ^ (m 1) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, mul_assoc]

private theorem fin2_degree_add (a b : Fin 2 →₀ ℕ) :
    Finsupp.degree (a + b) = Finsupp.degree a + Finsupp.degree b := by
  simp only [Finsupp.degree_eq_weight_one, map_add]

private theorem homogeneousComponent_mul (d : ℕ) (G F : MvPolynomial (Fin 2) (ZMod p)) :
    MvPolynomial.homogeneousComponent d (G * F) =
      ∑ x ∈ Finset.antidiagonal d,
        MvPolynomial.homogeneousComponent x.1 G * MvPolynomial.homogeneousComponent x.2 F := by
  classical
  ext m
  rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_mul, MvPolynomial.coeff_homogeneousComponent]
  by_cases hm : Finsupp.degree m = d
  · rw [ite_eq_left hm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hsum_w : Finsupp.degree y.1 + Finsupp.degree y.2 = d := by
      rw [← fin2_degree_add, Finset.mem_antidiagonal.mp hy, hm]
    rw [Finset.sum_eq_single (Finsupp.degree y.1, Finsupp.degree y.2)]
    · simp
    · intro x _ hne
      by_cases h1 : Finsupp.degree y.1 = x.1
      · have h2 : Finsupp.degree y.2 ≠ x.2 := fun h2 =>
          hne (Prod.ext h1.symm h2.symm)
        rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hsum_w) hnot
  · rw [ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    by_cases h1 : Finsupp.degree y.1 = x.1
    · have h2 : Finsupp.degree y.2 ≠ x.2 := by
        intro h2
        apply hm
        rw [← Finset.mem_antidiagonal.mp hy, fin2_degree_add, h1, h2, Finset.mem_antidiagonal.mp hx]
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private theorem proj_eq_homogeneousComponent (d : ℕ) (F : MvPolynomial (Fin 2) (ZMod p)) :
    GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) d F =
      MvPolynomial.homogeneousComponent d F :=
  MvPolynomial.decomposition.decompose'_apply F d

private theorem homogenize_isHomogeneous {d : ℕ} {g : Polynomial (ZMod p)} (hd : g.natDegree ≤ d) :
    (homogenize p d g).IsHomogeneous d := by
  unfold homogenize
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have hid : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans hd
  have h1 : (MvPolynomial.C (g.coeff i) : MvPolynomial (Fin 2) (ZMod p)).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)
  have h2 : ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ (d - i)).IsHomogeneous (d - i) := by
    simpa using (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)).pow (d - i)
  have h3 : ((MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ i).IsHomogeneous i := by
    simpa using (MvPolynomial.isHomogeneous_X (ZMod p) (1 : Fin 2)).pow i
  have h123 := (h1.mul h2).mul h3
  have hdeg : 0 + (d - i) + i = d := by omega
  rwa [hdeg] at h123

private theorem dehom_homogenize (d : ℕ) (g : Polynomial (ZMod p)) :
    dehom p (homogenize p d g) = g := by
  unfold homogenize
  rw [map_sum]
  calc ∑ i ∈ g.support,
        dehom p (MvPolynomial.C (g.coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
          (MvPolynomial.X (1 : Fin 2)) ^ i)
      = ∑ i ∈ g.support, Polynomial.C (g.coeff i) * Polynomial.X ^ i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [map_mul, map_pow]
    _ = g := g.as_sum_support_C_mul_X_pow.symm

private theorem homogeneous_eq_homogenize {d : ℕ} {F : MvPolynomial (Fin 2) (ZMod p)}
    (hF : F.IsHomogeneous d) :
    homogenize p d (dehom p F) = F := by
  classical
  have hdeg_le : ∀ m ∈ F.support, m 0 + m 1 = d := by
    intro m hm
    have hdeg := hF (MvPolynomial.mem_support_iff.mp hm)
    exact (fin2_weight m).symm.trans hdeg
  have hdehom_coeff : ∀ i : ℕ, (dehom p F).coeff i =
      if h : i ≤ d then
        F.coeff (Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) i)
      else 0 := by
    intro i
    conv_lhs => rw [F.as_sum, map_sum]
    change (Polynomial.lcoeff (ZMod p) i)
      (∑ m ∈ F.support, dehom p (MvPolynomial.monomial m (F.coeff m))) = _
    rw [map_sum]
    have hterm : ∀ m ∈ F.support,
        (Polynomial.lcoeff (ZMod p) i) (dehom p (MvPolynomial.monomial m (F.coeff m))) =
          if m 1 = i then F.coeff m else 0 := by
      intro m _
      rw [Polynomial.lcoeff_apply, fin2_monomial_eq p m (F.coeff m), map_mul, map_mul, map_pow,
        map_pow, dehom_C, dehom_X0, dehom_X1, one_pow, mul_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h1 : m 1 = i
      · rw [ite_eq_left h1.symm, ite_eq_left h1, mul_one]
      · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    by_cases hi : i ≤ d
    · rw [dite_eq_left hi]
      let m₀ : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) i
      have hm₀_0 : m₀ 0 = d - i := by simp [m₀]
      have hm₀_1 : m₀ 1 = i := by simp [m₀]
      have hm₀_eq : ∀ m ∈ F.support, m 1 = i ↔ m = m₀ := by
        intro m hm
        have hsum := hdeg_le m hm
        constructor
        · intro hm1
          ext j
          fin_cases j
          · change m 0 = m₀ 0; rw [hm₀_0]; omega
          · change m 1 = m₀ 1; rw [hm₀_1]; exact hm1
        · rintro rfl
          exact hm₀_1
      by_cases hm₀ : m₀ ∈ F.support
      · rw [Finset.sum_eq_single m₀]
        · rw [ite_eq_left hm₀_1]
        · intro m hm hne
          exact ite_eq_right (fun h => hne ((hm₀_eq m hm).mp h))
        · intro h; exact absurd hm₀ h
      · rw [Finset.sum_eq_zero]
        · exact (MvPolynomial.notMem_support_iff.mp hm₀).symm
        · intro m hm
          exact ite_eq_right (fun h => hm₀ ((hm₀_eq m hm).mp h ▸ hm))
    · rw [dite_eq_right hi]
      apply Finset.sum_eq_zero
      intro m hm
      have hsum := hdeg_le m hm
      exact ite_eq_right (fun h => hi (by omega))
  ext m
  unfold homogenize
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i ∈ (dehom p F).support,
      (MvPolynomial.C ((dehom p F).coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
        (MvPolynomial.X (1 : Fin 2)) ^ i).coeff m =
        if m = Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) i
        then (dehom p F).coeff i else 0 := by
    intro i _
    let mi : Fin 2 →₀ ℕ := Finsupp.single (0 : Fin 2) (d - i) + Finsupp.single (1 : Fin 2) i
    have hmi0 : mi 0 = d - i := by simp [mi]
    have hmi1 : mi 1 = i := by simp [mi]
    have hmon : MvPolynomial.C ((dehom p F).coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
        (MvPolynomial.X (1 : Fin 2)) ^ i = MvPolynomial.monomial mi ((dehom p F).coeff i) := by
      rw [fin2_monomial_eq p mi, hmi0, hmi1]
    rw [hmon, MvPolynomial.coeff_monomial]
    by_cases hm_eq : m = mi
    · rw [ite_eq_left hm_eq.symm, ite_eq_left hm_eq]
    · rw [ite_eq_right (Ne.symm hm_eq), ite_eq_right hm_eq]
  rw [Finset.sum_congr rfl hterm]
  by_cases hm : m ∈ F.support
  · have hsum := hdeg_le m hm
    have hm1_le : m 1 ≤ d := by omega
    have hm_eq : m = Finsupp.single (0 : Fin 2) (d - m 1) + Finsupp.single (1 : Fin 2) (m 1) := by
      ext j
      fin_cases j
      · simp; omega
      · simp
    have hm1_supp : m 1 ∈ (dehom p F).support := by
      rw [Polynomial.mem_support_iff, hdehom_coeff (m 1), dite_eq_left hm1_le, ← hm_eq]
      exact MvPolynomial.mem_support_iff.mp hm
    rw [Finset.sum_eq_single (m 1)]
    · rw [ite_eq_left hm_eq, hdehom_coeff (m 1), dite_eq_left hm1_le, ← hm_eq]
    · intro i _ hne
      exact ite_eq_right (fun h => hne (by
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
        simp at h1
        exact h1.symm))
    · intro h; exact absurd hm1_supp h
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    apply Finset.sum_eq_zero
    intro i hi
    refine ite_eq_right (fun h => ?_)
    have hi_le : i ≤ d := by
      by_contra hgt
      have h0 := hdehom_coeff i
      rw [dite_eq_right hgt] at h0
      exact Polynomial.mem_support_iff.mp hi h0
    have hc := hdehom_coeff i
    rw [dite_eq_left hi_le, ← h, MvPolynomial.notMem_support_iff.mp hm] at hc
    exact Polynomial.mem_support_iff.mp hi hc

private theorem dehom_eq_zero_of_homogeneous {d : ℕ} {F : MvPolynomial (Fin 2) (ZMod p)}
    (hF : F.IsHomogeneous d) (h0 : dehom p F = 0) : F = 0 := by
  rw [← homogeneous_eq_homogenize p hF, h0]
  simp [homogenize]

private theorem dehom_natDegree_le_of_homogeneous {d : ℕ} {F : MvPolynomial (Fin 2) (ZMod p)}
    (hF : F.IsHomogeneous d) : (dehom p F).natDegree ≤ d := by
  by_contra hgt
  rw [not_le] at hgt
  have hne : dehom p F ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hgt; omega
  let D := (dehom p F).natDegree
  have hlead : (dehom p F).coeff D ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hne
  have hcoeff0 : (dehom p F).coeff D = 0 := by
    conv_lhs => rw [F.as_sum, map_sum]
    change (Polynomial.lcoeff (ZMod p) D)
      (∑ m ∈ F.support, dehom p (MvPolynomial.monomial m (F.coeff m))) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    have hdeg := hF (MvPolynomial.mem_support_iff.mp hm)
    have hsum : m 0 + m 1 = d := (fin2_weight m).symm.trans hdeg
    rw [Polynomial.lcoeff_apply, fin2_monomial_eq p m (F.coeff m), map_mul, map_mul, map_pow,
      map_pow, dehom_C, dehom_X0, dehom_X1, one_pow, mul_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    rw [ite_eq_right (by omega : D ≠ m 1), mul_zero]
  exact hlead hcoeff0

/-- The point at infinity `(X₀)` in `ProjLine p`. -/
def projInf : ProjLine p := by
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) := Ideal.span {MvPolynomial.X (0 : Fin 2)}
  have hhom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) := by
    intro d F hF
    change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) d F ∈ I
    rw [proj_eq_homogeneousComponent p d F]
    rcases Ideal.mem_span_singleton.mp hF with ⟨G, rfl⟩
    rw [homogeneousComponent_mul p d (MvPolynomial.X (0 : Fin 2)) G]
    refine I.sum_mem fun x _ => ?_
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2))]
    by_cases hx1 : x.1 = 1
    · rw [ite_eq_left hx1]
      exact I.mul_mem_right _ (Ideal.subset_span (Set.mem_singleton _))
    · rw [ite_eq_right hx1, zero_mul]
      exact I.zero_mem
  have hprime : I.IsPrime := by
    let ev : MvPolynomial (Fin 2) (ZMod p) →+* Polynomial (ZMod p) :=
      MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin 2 => if i = 0 then 0 else Polynomial.X)
    have hker : RingHom.ker ev = I := by
      ext F
      rw [RingHom.mem_ker, Ideal.mem_span_singleton]
      constructor
      · intro hF
        have hzero : ∀ m ∈ F.support, m 0 ≠ 0 := by
          intro m hm hm0
          have hc : (ev F).coeff (m 1) = F.coeff m := by
            conv_lhs => rw [F.as_sum, map_sum]
            change (Polynomial.lcoeff (ZMod p) (m 1))
              (∑ k ∈ F.support, ev (MvPolynomial.monomial k (F.coeff k))) = _
            rw [map_sum]
            rw [Finset.sum_eq_single m]
            · rw [Polynomial.lcoeff_apply, fin2_monomial_eq p m (F.coeff m), map_mul, map_mul,
                map_pow, map_pow, hm0, pow_zero, mul_one]
              simp [ev]
            · intro k _ hkm
              rw [Polynomial.lcoeff_apply, fin2_monomial_eq p k (F.coeff k), map_mul, map_mul,
                map_pow, map_pow]
              by_cases hk0 : k 0 = 0
              · rw [hk0, pow_zero, mul_one]
                have hk1 : k 1 ≠ m 1 := by
                  intro heq1
                  apply hkm
                  ext j; fin_cases j <;> [exact hk0.trans hm0.symm; exact heq1]
                have hev1 : ev (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by simp [ev]
                have hevC : ev (MvPolynomial.C (F.coeff k)) = Polynomial.C (F.coeff k) := by simp [ev]
                rw [hevC, hev1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
                  ite_eq_right hk1.symm, mul_zero]
              · have h0p : ev (MvPolynomial.X (0 : Fin 2)) ^ k 0 = 0 := by
                  simp [ev, zero_pow hk0]
                rw [h0p, mul_zero, zero_mul, Polynomial.coeff_zero]
            · intro h; exact absurd hm h
          rw [hF, Polynomial.coeff_zero] at hc
          exact MvPolynomial.mem_support_iff.mp hm hc.symm
        refine ⟨∑ m ∈ F.support, MvPolynomial.monomial (m - Finsupp.single (0 : Fin 2) 1) (F.coeff m), ?_⟩
        rw [Finset.mul_sum]
        conv_lhs => rw [F.as_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hge : 1 ≤ m 0 := Nat.pos_of_ne_zero (hzero m hm)
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        have hadd : Finsupp.single (0 : Fin 2) 1 + (m - Finsupp.single (0 : Fin 2) 1) = m := by
          ext j
          fin_cases j
          · simp; omega
          · simp
        rw [hadd]
      · rintro ⟨G, rfl⟩
        simp [ev]
    rw [← hker]
    exact RingHom.ker_isPrime ev
  have hnot_irr : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) ≤
      ⟨I, hhom⟩ := by
    intro hle
    have hX1 : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, proj_eq_homogeneousComponent,
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (ZMod p) (1 : Fin 2))]
      simp
    have hmem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈ I := hle hX1
    rw [Ideal.mem_span_singleton] at hmem
    rcases hmem with ⟨G, hG⟩
    have hev := congrArg
      (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ZMod p) else 1)) hG
    simp at hev
  exact ⟨⟨I, hhom⟩, hprime, hnot_irr⟩

theorem X0_mem_projInf :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈ (projInf p).asHomogeneousIdeal :=
  Ideal.subset_span (Set.mem_singleton _)

/-- Embed `PrimeSpectrum (Polynomial (ZMod p))` into `ProjLine p` as the standard affine chart
`D_+(X₀)` via `P ↦ {F | ∀ d, dehom (F_d) ∈ P}`. -/
def projOfAffine (P : PrimeSpectrum (Polynomial (ZMod p))) : ProjLine p := by
  let I : Ideal (MvPolynomial (Fin 2) (ZMod p)) :=
    { carrier := {F | ∀ d : ℕ, dehom p (MvPolynomial.homogeneousComponent d F) ∈ P.asIdeal}
      add_mem' := fun {F G} hF hG d => by
        change dehom p (MvPolynomial.homogeneousComponent d (F + G)) ∈ P.asIdeal
        rw [map_add, map_add]
        exact P.asIdeal.add_mem (hF d) (hG d)
      zero_mem' := fun d => by simp
      smul_mem' := fun G {F} hF d => by
        change dehom p (MvPolynomial.homogeneousComponent d (G * F)) ∈ P.asIdeal
        rw [homogeneousComponent_mul p d G F, map_sum]
        refine P.asIdeal.sum_mem fun x _ => ?_
        rw [map_mul]
        exact P.asIdeal.mul_mem_left _ (hF x.2) }
  have hhom : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) := by
    intro d F hF
    change GradedRing.proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) d F ∈ I
    rw [proj_eq_homogeneousComponent p d F]
    intro k
    by_cases hkd : k = d
    · subst hkd
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous k F),
        ite_eq_left rfl]
      exact hF k
    · rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.homogeneousComponent_isHomogeneous d F)]
      rw [ite_eq_right hkd, map_zero]
      exact P.asIdeal.zero_mem
  have hprime : I.IsPrime := by
    classical
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : MvPolynomial (Fin 2) (ZMod p)) ∈ I := htop ▸ Submodule.mem_top
      have h0 := h1 0
      rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_one _ _),
        ite_eq_left rfl, map_one] at h0
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h0)
    · intro F G hFG
      by_contra hnor
      push Not at hnor
      have hF : ∃ i, dehom p (MvPolynomial.homogeneousComponent i F) ∉ P.asIdeal := by
        by_contra hall; push Not at hall; exact hnor.1 hall
      have hG : ∃ j, dehom p (MvPolynomial.homogeneousComponent j G) ∉ P.asIdeal := by
        by_contra hall; push Not at hall; exact hnor.2 hall
      let i := Nat.find hF
      let j := Nat.find hG
      have hi : dehom p (MvPolynomial.homogeneousComponent i F) ∉ P.asIdeal := Nat.find_spec hF
      have hj : dehom p (MvPolynomial.homogeneousComponent j G) ∉ P.asIdeal := Nat.find_spec hG
      have hmin_i : ∀ a < i, dehom p (MvPolynomial.homogeneousComponent a F) ∈ P.asIdeal :=
        fun a ha => by by_contra hn; exact Nat.find_min hF ha hn
      have hmin_j : ∀ b < j, dehom p (MvPolynomial.homogeneousComponent b G) ∈ P.asIdeal :=
        fun b hb => by by_contra hn; exact Nat.find_min hG hb hn
      have hmem := hFG (i + j)
      change dehom p (MvPolynomial.homogeneousComponent (i + j) (F * G)) ∈ P.asIdeal at hmem
      rw [homogeneousComponent_mul p (i + j) F G, map_sum] at hmem
      have hsplit :
          ∑ x ∈ Finset.antidiagonal (i + j),
              dehom p (MvPolynomial.homogeneousComponent x.1 F * MvPolynomial.homogeneousComponent x.2 G) =
            dehom p (MvPolynomial.homogeneousComponent i F) *
              dehom p (MvPolynomial.homogeneousComponent j G) +
            ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j),
              dehom p (MvPolynomial.homogeneousComponent x.1 F * MvPolynomial.homogeneousComponent x.2 G) := by
        have h := Finset.add_sum_erase (Finset.antidiagonal (i + j))
          (fun x : ℕ × ℕ =>
            dehom p (MvPolynomial.homogeneousComponent x.1 F * MvPolynomial.homogeneousComponent x.2 G))
          ((Finset.mem_antidiagonal (a := (i, j))).mpr rfl)
        rw [map_mul] at h
        exact h.symm
      have hrest :
          ∑ x ∈ (Finset.antidiagonal (i + j)).erase (i, j),
            dehom p (MvPolynomial.homogeneousComponent x.1 F * MvPolynomial.homogeneousComponent x.2 G) ∈
              P.asIdeal := by
        refine P.asIdeal.sum_mem fun x hx => ?_
        have hne : x ≠ (i, j) := (Finset.mem_erase.mp hx).1
        have hsum : x.1 + x.2 = i + j := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
        rw [map_mul]
        by_cases h1 : x.1 < i
        · exact P.asIdeal.mul_mem_right _ (hmin_i x.1 h1)
        · have h2 : x.2 < j := by
            by_contra hge
            apply hne
            ext <;> omega
          exact P.asIdeal.mul_mem_left _ (hmin_j x.2 h2)
      rw [hsplit] at hmem
      have hprod : dehom p (MvPolynomial.homogeneousComponent i F) *
          dehom p (MvPolynomial.homogeneousComponent j G) ∈ P.asIdeal := by
        have := P.asIdeal.sub_mem hmem hrest
        rwa [add_sub_cancel_right] at this
      rcases P.isPrime.mem_or_mem hprod with h1 | h2
      · exact hi h1
      · exact hj h2
  have hnot_irr : ¬ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) ≤
      ⟨I, hhom⟩ := by
    intro hle
    have hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p)) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, proj_eq_homogeneousComponent,
        MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2))]
      simp
    have hmem : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈ I := hle hX0
    have h1 := hmem 1
    rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)),
      ite_eq_left rfl, dehom_X0] at h1
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact ⟨⟨I, hhom⟩, hprime, hnot_irr⟩

theorem X0_notMem_projOfAffine (P : PrimeSpectrum (Polynomial (ZMod p))) :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∉
      (projOfAffine p P).asHomogeneousIdeal := by
  intro hmem
  have h1 := hmem 1
  rw [MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)),
    ite_eq_left rfl, dehom_X0] at h1
  exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- Bijection `RawGaussFiber p ≃ ProjLine p` sending `⟨none⟩ ↦ (X₀)` and `⟨some P⟩ ↦ projOfAffine p P`. -/
@[expose] def rawToProj (x : RawGaussFiber p) : ProjLine p :=
  match x.toOption with
  | none => projInf p
  | some P => projOfAffine p P

theorem rawToProj_injective : Function.Injective (rawToProj p) := by
  intro x y hxy
  rcases x with ⟨none | P⟩
  · rcases y with ⟨none | Q⟩
    · rfl
    · exfalso
      have h0 := X0_mem_projInf p
      change (MvPolynomial.X (0 : Fin 2)) ∈ (rawToProj p ⟨none⟩).asHomogeneousIdeal at h0
      rw [hxy] at h0
      exact X0_notMem_projOfAffine p Q h0
  · rcases y with ⟨none | Q⟩
    · exfalso
      have h0 := X0_mem_projInf p
      change (MvPolynomial.X (0 : Fin 2)) ∈ (rawToProj p ⟨none⟩).asHomogeneousIdeal at h0
      rw [← hxy] at h0
      exact X0_notMem_projOfAffine p P h0
    · apply RawGaussFiber.ext
      change some P = some Q
      congr 1
      apply PrimeSpectrum.ext
      ext g
      have hmem_hom : ∀ R : PrimeSpectrum (Polynomial (ZMod p)),
          homogenize p g.natDegree g ∈ (projOfAffine p R).asHomogeneousIdeal ↔ g ∈ R.asIdeal := by
        intro R
        constructor
        · intro hg
          have hd := hg g.natDegree
          rw [MvPolynomial.homogeneousComponent_of_mem (homogenize_isHomogeneous p le_rfl),
            ite_eq_left rfl, dehom_homogenize] at hd
          exact hd
        · intro hg d
          rw [MvPolynomial.homogeneousComponent_of_mem (homogenize_isHomogeneous p le_rfl)]
          by_cases hd : d = g.natDegree
          · rw [ite_eq_left hd, dehom_homogenize]; exact hg
          · rw [ite_eq_right hd, map_zero]; exact R.asIdeal.zero_mem
      rw [← hmem_hom P, ← hmem_hom Q]
      change homogenize p g.natDegree g ∈ (rawToProj p ⟨some P⟩).asHomogeneousIdeal ↔
        homogenize p g.natDegree g ∈ (rawToProj p ⟨some Q⟩).asHomogeneousIdeal
      rw [hxy]

theorem rawToProj_surjective : Function.Surjective (rawToProj p) := by
  intro z
  by_cases hX0 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∈ z.asHomogeneousIdeal
  · refine ⟨⟨none⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.toIdeal_injective
    ext F
    change F ∈ (projInf p).asHomogeneousIdeal.toIdeal ↔ F ∈ z.asHomogeneousIdeal.toIdeal
    rw [MvPolynomial.mem_iff_homogeneousComponent_mem (projInf p).asHomogeneousIdeal.isHomogeneous,
      MvPolynomial.mem_iff_homogeneousComponent_mem z.asHomogeneousIdeal.isHomogeneous]
    refine forall_congr' fun d => ?_
    let G := MvPolynomial.homogeneousComponent d F
    have hG : G.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
    constructor
    · intro hmem
      have hdvd : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∣ G :=
        Ideal.mem_span_singleton.mp hmem
      rcases hdvd with ⟨H, hH⟩
      change G ∈ z.asHomogeneousIdeal.toIdeal
      rw [hH]
      exact z.asHomogeneousIdeal.toIdeal.mul_mem_right H hX0
    · intro hmem
      have hX1_notMem : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ∉ z.asHomogeneousIdeal := by
        intro hX1
        apply z.not_irrelevant_le
        intro H hH
        rw [HomogeneousIdeal.mem_irrelevant_iff, proj_eq_homogeneousComponent] at hH
        have hH0 : H.coeff 0 = 0 := by
          have hc := congrArg (fun q : MvPolynomial (Fin 2) (ZMod p) => q.coeff 0) hH
          rw [MvPolynomial.coeff_homogeneousComponent] at hc
          simpa using hc
        rw [H.as_sum]
        refine z.asHomogeneousIdeal.toIdeal.sum_mem fun m hm => ?_
        have hne0 : m ≠ 0 := by
          intro h0
          rw [h0] at hm
          exact MvPolynomial.mem_support_iff.mp hm hH0
        have hor : 0 < m 0 ∨ 0 < m 1 := by
          by_contra hnor; push Not at hnor
          apply hne0; ext j; fin_cases j <;> simp <;> omega
        rw [fin2_monomial_eq p m (H.coeff m)]
        rcases hor with h0 | h1
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          rw [hk, pow_succ]
          exact z.asHomogeneousIdeal.toIdeal.mul_mem_right _
            (z.asHomogeneousIdeal.toIdeal.mul_mem_left _
              (z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hX0))
        · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
          rw [hk, pow_succ]
          exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _
            (z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hX1)
      let c : ZMod p := (dehom p G).coeff d
      have hsub : G - MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2)) ^ d ∈
          (projInf p).asHomogeneousIdeal.toIdeal := by
        change G - MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2)) ^ d ∈
          Ideal.span {MvPolynomial.X (0 : Fin 2)}
        rw [Ideal.mem_span_singleton]
        rw [← homogeneous_eq_homogenize p hG]
        unfold homogenize
        have hrew :
            (∑ i ∈ (dehom p G).support,
              MvPolynomial.C ((dehom p G).coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
                (MvPolynomial.X (1 : Fin 2)) ^ i) - MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2)) ^ d =
            ∑ i ∈ (dehom p G).support.erase d,
              MvPolynomial.C ((dehom p G).coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ (d - i) *
                (MvPolynomial.X (1 : Fin 2)) ^ i := by
          by_cases hd : d ∈ (dehom p G).support
          · rw [← Finset.add_sum_erase _ _ hd, Nat.sub_self, pow_zero, mul_one, add_sub_cancel_left]
          · rw [Finset.erase_eq_of_notMem hd]
            have hc0 : c = 0 := Polynomial.notMem_support_iff.mp hd
            simp [hc0]
        rw [hrew]
        refine Finset.dvd_sum fun i hi => ?_
        have hne : i ≠ d := (Finset.mem_erase.mp hi).1
        have hle : i ≤ d :=
          (Polynomial.le_natDegree_of_mem_supp i (Finset.mem_erase.mp hi).2).trans
            (dehom_natDegree_le_of_homogeneous p hG)
        have hpos : 0 < d - i := by omega
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hk, pow_succ]
        exact ⟨MvPolynomial.C ((dehom p G).coeff i) * (MvPolynomial.X (0 : Fin 2)) ^ k *
          (MvPolynomial.X (1 : Fin 2)) ^ i, by ring⟩
      have hsub_z : G - MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2)) ^ d ∈
          z.asHomogeneousIdeal.toIdeal := by
        rcases Ideal.mem_span_singleton.mp hsub with ⟨Q, hQ⟩
        rw [hQ]
        exact z.asHomogeneousIdeal.toIdeal.mul_mem_right Q hX0
      have hcX1 : MvPolynomial.C c * (MvPolynomial.X (1 : Fin 2)) ^ d ∈
          z.asHomogeneousIdeal.toIdeal := by
        have := z.asHomogeneousIdeal.toIdeal.sub_mem hmem hsub_z
        rwa [sub_sub_cancel] at this
      have hc0 : c = 0 := by
        by_contra hc
        have hunit : IsUnit (MvPolynomial.C c : MvPolynomial (Fin 2) (ZMod p)) :=
          (IsUnit.mk0 c hc).map MvPolynomial.C
        have hX1d : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ d ∈
            z.asHomogeneousIdeal.toIdeal := by
          rcases hunit.exists_left_inv with ⟨u, hu⟩
          have := z.asHomogeneousIdeal.toIdeal.mul_mem_left u hcX1
          rwa [← mul_assoc, hu, one_mul] at this
        exact hX1_notMem (z.isPrime.mem_of_pow_mem d hX1d)
      rw [hc0, map_zero, zero_mul, sub_zero] at hsub
      exact hsub
  · let I0 : Ideal (Polynomial (ZMod p)) :=
      { carrier := {g | homogenize p g.natDegree g ∈ z.asHomogeneousIdeal.toIdeal}
        add_mem' := fun {g₁ g₂} hg₁ hg₂ => by
          change homogenize p (g₁ + g₂).natDegree (g₁ + g₂) ∈ z.asHomogeneousIdeal.toIdeal
          let D := max g₁.natDegree g₂.natDegree
          have hD1 : g₁.natDegree ≤ D := le_max_left _ _
          have hD2 : g₂.natDegree ≤ D := le_max_right _ _
          have hD12 : (g₁ + g₂).natDegree ≤ D := Polynomial.natDegree_add_le g₁ g₂
          have hmul_hom : ∀ (g : Polynomial (ZMod p)) (d : ℕ) (hd : g.natDegree ≤ d),
              (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ (d - g.natDegree) *
                homogenize p g.natDegree g = homogenize p d g := by
            intro g d hd
            have hhom_lhs : ((MvPolynomial.X (0 : Fin 2)) ^ (d - g.natDegree) *
                homogenize p g.natDegree g).IsHomogeneous d := by
              have h1 := (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)).pow (d - g.natDegree)
              have h2 := homogenize_isHomogeneous p (g := g) le_rfl
              have h3 := h1.mul h2
              have hdeg : 1 * (d - g.natDegree) + g.natDegree = d := by omega
              rwa [hdeg] at h3
            rw [← homogeneous_eq_homogenize p hhom_lhs, map_mul, map_pow, dehom_X0, one_pow,
              one_mul, dehom_homogenize]
          have h1 : homogenize p D g₁ ∈ z.asHomogeneousIdeal.toIdeal := by
            rw [← hmul_hom g₁ D hD1]
            exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hg₁
          have h2 : homogenize p D g₂ ∈ z.asHomogeneousIdeal.toIdeal := by
            rw [← hmul_hom g₂ D hD2]
            exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hg₂
          have hsum_eq : homogenize p D g₁ + homogenize p D g₂ = homogenize p D (g₁ + g₂) := by
            have hhom_sum : (homogenize p D g₁ + homogenize p D g₂).IsHomogeneous D :=
              (homogenize_isHomogeneous p hD1).add (homogenize_isHomogeneous p hD2)
            rw [← homogeneous_eq_homogenize p hhom_sum, map_add, dehom_homogenize, dehom_homogenize]
          have hDmem : homogenize p D (g₁ + g₂) ∈ z.asHomogeneousIdeal.toIdeal :=
            hsum_eq ▸ z.asHomogeneousIdeal.toIdeal.add_mem h1 h2
          rw [← hmul_hom (g₁ + g₂) D hD12] at hDmem
          rcases z.isPrime.mem_or_mem hDmem with hpow | hok
          · exact False.elim (hX0 (z.isPrime.mem_of_pow_mem _ hpow))
          · exact hok
        zero_mem' := by simp [homogenize]
        smul_mem' := fun a {g} hg => by
          change homogenize p (a * g).natDegree (a * g) ∈ z.asHomogeneousIdeal.toIdeal
          by_cases ha : a = 0
          · simp [ha, homogenize]
          by_cases hg0 : g = 0
          · simp [hg0, homogenize]
          have hdeg : (a * g).natDegree = a.natDegree + g.natDegree :=
            Polynomial.natDegree_mul ha hg0
          have hprod : homogenize p a.natDegree a * homogenize p g.natDegree g =
              homogenize p (a * g).natDegree (a * g) := by
            have hhom_p : (homogenize p a.natDegree a * homogenize p g.natDegree g).IsHomogeneous
                (a * g).natDegree := by
              rw [hdeg]
              exact (homogenize_isHomogeneous p le_rfl).mul (homogenize_isHomogeneous p le_rfl)
            rw [← homogeneous_eq_homogenize p hhom_p, map_mul, dehom_homogenize, dehom_homogenize]
          rw [← hprod]
          exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hg }
    have hI0_prime : I0.IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have h1 : (1 : Polynomial (ZMod p)) ∈ I0 := htop ▸ Submodule.mem_top
        change homogenize p (1 : Polynomial (ZMod p)).natDegree 1 ∈ z.asHomogeneousIdeal.toIdeal at h1
        have hhom1 : homogenize p (1 : Polynomial (ZMod p)).natDegree 1 = 1 := by
          have h1 := homogeneous_eq_homogenize p (MvPolynomial.isHomogeneous_one (Fin 2) (ZMod p))
          rw [map_one] at h1
          rw [Polynomial.natDegree_one, h1]
        rw [hhom1] at h1
        exact z.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
      · intro a b hab
        by_cases ha : a = 0
        · left; subst ha; exact I0.zero_mem
        by_cases hb : b = 0
        · right; subst hb; exact I0.zero_mem
        have hdeg : (a * b).natDegree = a.natDegree + b.natDegree :=
          Polynomial.natDegree_mul ha hb
        have hprod : homogenize p a.natDegree a * homogenize p b.natDegree b =
            homogenize p (a * b).natDegree (a * b) := by
          have hhom_p : (homogenize p a.natDegree a * homogenize p b.natDegree b).IsHomogeneous
              (a * b).natDegree := by
            rw [hdeg]
            exact (homogenize_isHomogeneous p le_rfl).mul (homogenize_isHomogeneous p le_rfl)
          rw [← homogeneous_eq_homogenize p hhom_p, map_mul, dehom_homogenize, dehom_homogenize]
        change homogenize p (a * b).natDegree (a * b) ∈ z.asHomogeneousIdeal.toIdeal at hab
        rw [← hprod] at hab
        exact z.isPrime.mem_or_mem hab
    let P : PrimeSpectrum (Polynomial (ZMod p)) := ⟨I0, hI0_prime⟩
    refine ⟨⟨some P⟩, ?_⟩
    apply ProjectiveSpectrum.ext
    apply HomogeneousIdeal.toIdeal_injective
    ext F
    change F ∈ (projOfAffine p P).asHomogeneousIdeal.toIdeal ↔ F ∈ z.asHomogeneousIdeal.toIdeal
    rw [MvPolynomial.mem_iff_homogeneousComponent_mem (projOfAffine p P).asHomogeneousIdeal.isHomogeneous,
      MvPolynomial.mem_iff_homogeneousComponent_mem z.asHomogeneousIdeal.isHomogeneous]
    refine forall_congr' fun d => ?_
    let G := MvPolynomial.homogeneousComponent d F
    have hG : G.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d F
    have hmul_hom :
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod p)) ^ (d - (dehom p G).natDegree) *
          homogenize p (dehom p G).natDegree (dehom p G) = G := by
      have hd : (dehom p G).natDegree ≤ d := dehom_natDegree_le_of_homogeneous p hG
      have h1 := (MvPolynomial.isHomogeneous_X (ZMod p) (0 : Fin 2)).pow (d - (dehom p G).natDegree)
      have h2 := homogenize_isHomogeneous p (g := dehom p G) le_rfl
      have h3 : ((MvPolynomial.X (0 : Fin 2)) ^ (d - (dehom p G).natDegree) *
          homogenize p (dehom p G).natDegree (dehom p G)).IsHomogeneous d := by
        have h4 := h1.mul h2
        have hdeg : 1 * (d - (dehom p G).natDegree) + (dehom p G).natDegree = d := by omega
        rwa [hdeg] at h4
      rw [← homogeneous_eq_homogenize p h3, map_mul, map_pow, dehom_X0, one_pow, one_mul,
        dehom_homogenize, homogeneous_eq_homogenize p hG]
    change (∀ k, dehom p (MvPolynomial.homogeneousComponent k G) ∈ I0) ↔ G ∈ z.asHomogeneousIdeal.toIdeal
    have hforall : (∀ k, dehom p (MvPolynomial.homogeneousComponent k G) ∈ I0) ↔
        dehom p G ∈ I0 := by
      constructor
      · intro hall
        have hd := hall d
        rwa [MvPolynomial.homogeneousComponent_of_mem hG, ite_eq_left rfl] at hd
      · intro hmem k
        rw [MvPolynomial.homogeneousComponent_of_mem hG]
        by_cases hkd : k = d
        · rw [ite_eq_left hkd]; exact hmem
        · rw [ite_eq_right hkd, map_zero]; exact I0.zero_mem
    rw [hforall]
    change homogenize p (dehom p G).natDegree (dehom p G) ∈ z.asHomogeneousIdeal.toIdeal ↔
      G ∈ z.asHomogeneousIdeal.toIdeal
    constructor
    · intro hg
      rw [← hmul_hom]
      exact z.asHomogeneousIdeal.toIdeal.mul_mem_left _ hg
    · intro hg
      rw [← hmul_hom] at hg
      rcases z.isPrime.mem_or_mem hg with hpow | hok
      · exact False.elim (hX0 (z.isPrime.mem_of_pow_mem _ hpow))
      · exact hok

/-- **Exact open-set characterization of `ProjLine p = |ℙ¹_{𝔽_p}|`**:
`U` is open iff `U = ∅` or (`rawToProj p (etaPoint p) ∈ U` and `Uᶜ` is finite). -/
theorem isOpen_projLine_iff (U : Set (ProjLine p)) :
    IsOpen U ↔ U = ∅ ∨ (rawToProj p (etaPoint p) ∈ U ∧ Uᶜ.Finite) := by
  have heta_bot : (rawToProj p (etaPoint p)).asHomogeneousIdeal.toIdeal = ⊥ := by
    ext F
    simp only [Ideal.mem_bot]
    constructor
    · intro hF
      rw [← MvPolynomial.sum_homogeneousComponent F]
      apply Finset.sum_eq_zero
      intro d _
      have hd : dehom p (MvPolynomial.homogeneousComponent d F) ∈ (⊥ : Ideal (Polynomial (ZMod p))) := hF d
      rw [Ideal.mem_bot] at hd
      exact dehom_eq_zero_of_homogeneous p (MvPolynomial.homogeneousComponent_isHomogeneous d F) hd
    · rintro rfl d
      simp
  constructor
  · intro hU
    rw [ProjectiveSpectrum.isOpen_iff] at hU
    obtain ⟨s, hs⟩ := hU
    by_cases hs0 : ∀ F ∈ s, F = 0
    · left
      rw [← compl_univ, ← compl_inj_iff, compl_compl, hs]
      ext z
      simp only [ProjectiveSpectrum.mem_zeroLocus, mem_univ, iff_true]
      intro F hFs
      rw [hs0 F hFs]
      exact z.asHomogeneousIdeal.toIdeal.zero_mem
    · right
      push Not at hs0
      obtain ⟨F, hFs, hFne⟩ := hs0
      have heta_mem : rawToProj p (etaPoint p) ∈ U := by
        by_contra hnot
        have hmem_z : rawToProj p (etaPoint p) ∈ ProjectiveSpectrum.zeroLocus _ s := hs ▸ hnot
        have hFin : F ∈ (rawToProj p (etaPoint p)).asHomogeneousIdeal.toIdeal := hmem_z hFs
        rw [heta_bot, Ideal.mem_bot] at hFin
        exact hFne hFin
      refine ⟨heta_mem, ?_⟩
      have hex_comp : ∃ d, MvPolynomial.homogeneousComponent d F ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hFne
        rw [← MvPolynomial.sum_homogeneousComponent F]
        exact Finset.sum_eq_zero fun d _ => hall d
      obtain ⟨d, hd_ne⟩ := hex_comp
      let G := MvPolynomial.homogeneousComponent d F
      have hdehom_ne : dehom p G ≠ 0 := fun h0 =>
        hd_ne (dehom_eq_zero_of_homogeneous p (MvPolynomial.homogeneousComponent_isHomogeneous d F) h0)
      have hsub : Uᶜ ⊆ {projInf p} ∪
          (projOfAffine p '' {P : PrimeSpectrum (Polynomial (ZMod p)) | dehom p G ∈ P.asIdeal}) := by
        intro z hz
        obtain ⟨x, rfl⟩ := rawToProj_surjective p z
        rcases x with ⟨none | P⟩
        · exact Or.inl rfl
        · right
          refine ⟨P, ?_, rfl⟩
          have hmem_z : rawToProj p ⟨some P⟩ ∈ ProjectiveSpectrum.zeroLocus _ s := hs ▸ hz
          have hFin : F ∈ (projOfAffine p P).asHomogeneousIdeal.toIdeal := hmem_z hFs
          exact hFin d
      exact ((Set.finite_singleton (projInf p)).union
        ((finite_primeSpectrum_containing p hdehom_ne).image (projOfAffine p))).subset hsub
  · rintro (rfl | ⟨heta, hfin⟩)
    · exact isOpen_empty
    · have hclosed_pt : ∀ z ∈ Uᶜ, IsOpen ({z}ᶜ : Set (ProjLine p)) := by
        intro z hz
        obtain ⟨x, rfl⟩ := rawToProj_surjective p z
        rcases x with ⟨none | P⟩
        · have hbasic : ({rawToProj p ⟨none⟩}ᶜ : Set (ProjLine p)) =
              (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))
                (MvPolynomial.X (0 : Fin 2)) : Set (ProjLine p)) := by
            ext w
            obtain ⟨y, rfl⟩ := rawToProj_surjective p w
            simp only [mem_compl_iff, mem_singleton_iff, SetLike.mem_coe,
              ProjectiveSpectrum.mem_basicOpen]
            rcases y with ⟨none | Q⟩
            · simp [rawToProj, X0_mem_projInf]
            · simp only [rawToProj, X0_notMem_projOfAffine, not_false_eq_true, iff_true]
              intro hEq
              have h0 := X0_mem_projInf p
              rw [← hEq] at h0
              exact X0_notMem_projOfAffine p Q h0
          rw [hbasic]
          exact ProjectiveSpectrum.isOpen_basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))
        · have hPne : P.asIdeal ≠ ⊥ := by
            intro hbot
            have : (⟨some P⟩ : RawGaussFiber p) = etaPoint p := by
              apply RawGaussFiber.ext; change some P = some ⊥; congr 1; exact PrimeSpectrum.ext hbot
            exact hz (this ▸ heta)
          let h := primeGen p hPne
          have hh : Irreducible h := primeGen_irreducible p hPne
          let H := homogenize p h.natDegree h
          have hH : H.IsHomogeneous h.natDegree := homogenize_isHomogeneous p le_rfl
          have hbasic : ({rawToProj p ⟨some P⟩}ᶜ : Set (ProjLine p)) =
              (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))
                H : Set (ProjLine p)) := by
            ext w
            obtain ⟨y, rfl⟩ := rawToProj_surjective p w
            simp only [mem_compl_iff, mem_singleton_iff, SetLike.mem_coe,
              ProjectiveSpectrum.mem_basicOpen]
            rcases y with ⟨none | Q⟩
            · have hne : rawToProj p ⟨none⟩ ≠ rawToProj p ⟨some P⟩ := fun hEq =>
                (some_ne_inf p P).symm (rawToProj_injective p hEq)
              simp only [hne, not_false_eq_true, true_iff]
              intro hmem
              rcases Ideal.mem_span_singleton.mp hmem with ⟨Q, hQ⟩
              have hev := congrArg
                (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ZMod p) else 1)) hQ
              simp only [map_mul, MvPolynomial.eval_X, ↓reduceIte, zero_mul] at hev
              have hval : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ZMod p) else 1) H =
                  h.leadingCoeff := by
                dsimp only [H, homogenize]
                rw [map_sum]
                have hlead_mem : h.natDegree ∈ h.support :=
                  Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hh.ne_zero)
                rw [Finset.sum_eq_single h.natDegree]
                · simp only [Nat.sub_self, pow_zero, mul_one, map_mul, map_pow,
                    MvPolynomial.eval_C, MvPolynomial.eval_X, Polynomial.coeff_natDegree]
                  simp
                · intro i hi hne_i
                  have hle : i ≤ h.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
                  have hpos : h.natDegree - i ≠ 0 := by omega
                  simp [zero_pow hpos]
                · intro hnot; exact absurd hlead_mem hnot
              rw [hval] at hev
              exact Polynomial.leadingCoeff_ne_zero.mpr hh.ne_zero hev
            · have hmem_iff : H ∈ (rawToProj p ⟨some Q⟩).asHomogeneousIdeal ↔ h ∈ Q.asIdeal := by
                change (∀ d, dehom p (MvPolynomial.homogeneousComponent d H) ∈ Q.asIdeal) ↔ h ∈ Q.asIdeal
                constructor
                · intro hall
                  have hd := hall h.natDegree
                  rwa [MvPolynomial.homogeneousComponent_of_mem hH, ite_eq_left rfl,
                    dehom_homogenize] at hd
                · intro hmem d
                  rw [MvPolynomial.homogeneousComponent_of_mem hH]
                  by_cases hd : d = h.natDegree
                  · rw [ite_eq_left hd, dehom_homogenize]; exact hmem
                  · rw [ite_eq_right hd, map_zero]; exact Q.asIdeal.zero_mem
              rw [hmem_iff]
              constructor
              · intro hne hmem
                apply hne
                have hle : P.asIdeal ≤ Q.asIdeal := by
                  rw [← span_primeGen p hPne, Ideal.span_singleton_le_iff_mem]
                  exact hmem
                have hmax : P.asIdeal.IsMaximal := P.isPrime.isMaximal hPne
                have hQP : Q = P := PrimeSpectrum.ext (hmax.eq_of_le Q.isPrime.ne_top hle).symm
                subst hQP; rfl
              · intro hnotmem hEq
                have hQP : Q = P :=
                  Option.some.inj (congrArg RawGaussFiber.toOption (rawToProj_injective p hEq))
                subst hQP
                apply hnotmem
                rw [← span_primeGen p hPne]
                exact Ideal.subset_span (Set.mem_singleton _)
          rw [hbasic]
          exact ProjectiveSpectrum.isOpen_basicOpen
            (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))
      have hUeq : U = ⋂ z ∈ Uᶜ, ({z}ᶜ : Set (ProjLine p)) := by
        ext w
        simp only [Set.mem_iInter, mem_compl_iff, mem_singleton_iff]
        constructor
        · intro hw z hz hwz; exact hz (hwz ▸ hw)
        · intro h; by_contra hw; exact h w hw rfl
      rw [hUeq]
      exact hfin.isOpen_biInter hclosed_pt

/-- **Exact raw Gauss specialization closure homeomorphism** (`#4075#issuecomment-8042872912`):
`closure {η}_raw = RawGaussFiber p ≃ₜ |ℙ¹_{𝔽_p}| = ProjLine p`,
mapping `etaPoint p ↦ ⊥` and `infPoint p ↦ projInf p = (X₀)`. -/
@[expose] def rawFiberHomeoProj : RawGaussFiber p ≃ₜ ProjLine p where
  toEquiv := Equiv.ofBijective (rawToProj p) ⟨rawToProj_injective p, rawToProj_surjective p⟩
  continuous_toFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_projLine_iff] at hU
    rw [isOpen_rawGaussFiber_iff]
    rcases hU with rfl | ⟨heta, hfin⟩
    · left; simp
    · right
      refine ⟨heta, ?_⟩
      change (rawToProj p ⁻¹' U)ᶜ.Finite
      rw [← Set.preimage_compl]
      exact hfin.preimage (rawToProj_injective p).injOn
  continuous_invFun := by
    rw [continuous_def]
    intro U hU
    rw [isOpen_rawGaussFiber_iff] at hU
    rw [isOpen_projLine_iff]
    let e := Equiv.ofBijective (rawToProj p) ⟨rawToProj_injective p, rawToProj_surjective p⟩
    have hpre : e.symm ⁻¹' U = rawToProj p '' U := by
      ext z
      obtain ⟨x, rfl⟩ := rawToProj_surjective p z
      simp only [Set.mem_preimage, Set.mem_image, (rawToProj_injective p).eq_iff, exists_eq_right]
      have hsymm : e.symm (rawToProj p x) = x := e.symm_apply_apply x
      rw [hsymm]
    change e.symm ⁻¹' U = ∅ ∨ rawToProj p (etaPoint p) ∈ e.symm ⁻¹' U ∧ (e.symm ⁻¹' U)ᶜ.Finite
    rw [hpre]
    rcases hU with rfl | ⟨heta, hfin⟩
    · left; simp
    · right
      refine ⟨⟨etaPoint p, heta, rfl⟩, ?_⟩
      have hcompl : (rawToProj p '' U)ᶜ = rawToProj p '' Uᶜ := by
        ext z
        obtain ⟨x, rfl⟩ := rawToProj_surjective p z
        simp [(rawToProj_injective p).eq_iff]
      rw [hcompl]
      exact hfin.image (rawToProj p)

@[simp]
theorem rawFiberHomeoProj_apply (x : RawGaussFiber p) :
    rawFiberHomeoProj p x = rawToProj p x := rfl

@[simp]
theorem rawFiberHomeoProj_inf :
    rawFiberHomeoProj p (infPoint p) = projInf p := rfl

/-- Under `rawFiberHomeoProj`, the bounded `Spa(A, A°)` sub-fiber maps precisely onto the
standard affine open `D_+(X₀) = basicOpen (X 0)` of `|ℙ¹_{𝔽_p}|`, whose complement is `{∞}`. -/
theorem boundedFiber_image_eq_basicOpen :
    (rawFiberHomeoProj p) '' (Set.range (Subtype.val : BoundedGaussFiber p → RawGaussFiber p)) =
      (ProjectiveSpectrum.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ZMod p))
        (MvPolynomial.X (0 : Fin 2)) : Set (ProjLine p)) := by
  ext z
  obtain ⟨x, rfl⟩ := rawToProj_surjective p z
  simp only [Set.mem_image, Set.mem_range, Subtype.exists, exists_prop, exists_eq_right,
    rawFiberHomeoProj_apply, (rawToProj_injective p).eq_iff,
    SetLike.mem_coe, ProjectiveSpectrum.mem_basicOpen]
  rw [fiberValuation_powerBounded_iff]
  rcases x with ⟨none | P⟩
  · simp [infPoint, rawToProj, X0_mem_projInf]
  · constructor
    · intro _; exact X0_notMem_projOfAffine p P
    · intro _; exact some_ne_inf p P

/-- Under `rawFiberHomeoProj` and `boundedFiberHomeo`, the bounded inclusion
`BoundedGaussFiber p → RawGaussFiber p` agrees with the standard affine chart `projOfAffine`. -/
theorem rawFiberHomeoProj_subtype_val (x : BoundedGaussFiber p) :
    rawFiberHomeoProj p x.1 = projOfAffine p (boundedFiberHomeo p x) := by
  rcases x with ⟨⟨none | P⟩, hx⟩
  · exact False.elim (((fiberValuation_powerBounded_iff p ⟨none⟩).mp hx) rfl)
  · rfl

/-! #### 4.6 Two-chart `ℙ¹` overlap control (`#4075#issuecomment-8042872912`, item 4) -/

/-- The second rational disk chart `domain (fiberValuation p) T [1, T]` (`|T| ≥ 1`, i.e., `|T⁻¹| ≤ 1`)
is admissible (`1` is a unit). -/
theorem infChartAdmits : Admits (coord p) [1, coord p] :=
  admits_unit (e := (1 : (TateDisk p)ˣ)) (by simp)

/-- On the Gauss fiber, the second chart `domain (fiberValuation p) T [1, T]` is the complement of
the origin closed point `(T)` — in particular it contains `infPoint p` while excluding `vZero`. -/
theorem infChartDomain_eq_compl_origin :
    domain (fiberValuation p) (coord p) [1, coord p] =
      ({closedPoint p (Polynomial.irreducible_X (R := ZMod p))} : Set (RawGaussFiber p))ᶜ := by
  have hcoord_eq : (coord p : TateDisk p) =
      (liftPoly p (Polynomial.X : Polynomial (ZMod p)) : TateDisk p) := by
    have hnorm : ‖(coord p : TateDisk p) -
        (liftPoly p (Polynomial.X : Polynomial (ZMod p)) : TateDisk p)‖ = 0 := by
      have hsupp : (Polynomial.X : Polynomial (ZMod p)).support = {1} := by
        ext n
        simp only [Polynomial.mem_support_iff, Polynomial.coeff_X, Finset.mem_singleton]
        by_cases hn : n = 1
        · subst hn; simp
        · simp [ite_eq_right (Ne.symm hn), hn]
      change ‖polynomialMap ℚ_[p] Unit (MvPolynomial.X ()) -
        polynomialMap ℚ_[p] Unit (∑ i ∈ (Polynomial.X : Polynomial (ZMod p)).support,
          MvPolynomial.monomial (Finsupp.single () i)
            (((Polynomial.X : Polynomial (ZMod p)).coeff i).val : ℚ_[p]))‖ = 0
      rw [hsupp, Finset.sum_singleton, Polynomial.coeff_X_one, ZMod.val_one, Nat.cast_one,
        MvPolynomial.X, sub_self, norm_zero]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  ext x
  simp only [domain, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
  have hself : fiberValuation p x (coord p) ≤ fiberValuation p x (coord p) := le_rfl
  rw [and_iff_left hself]
  have hfin : fiberValuation p x (coord p) ≠ ⊤ := by
    rw [Ne, fiberValuation_top_iff]; exact coord_ne_zero p
  rw [and_iff_right hfin, hcoord_eq]
  have hmem := Set.ext_iff.mp
    (domain_liftPoly_one_eq_compl p (Polynomial.irreducible_X (R := ZMod p))) x
  simp only [domain, List.mem_singleton, forall_eq, mem_ofPred_eq, mem_compl_iff,
    mem_singleton_iff] at hmem
  have hfin' : fiberValuation p x (liftPoly p Polynomial.X : TateDisk p) ≠ ⊤ := by
    rw [← hcoord_eq]; exact hfin
  rwa [and_iff_right hfin'] at hmem

/-- The missing infinity refinement `v_∞` belongs to the second affine chart `|T⁻¹| ≤ 1`,
and the two charts cover the entire raw Gauss fiber `|ℙ¹_{𝔽_p}|`. -/
theorem infPoint_mem_infChartDomain :
    infPoint p ∈ domain (fiberValuation p) (coord p) [1, coord p] := by
  rw [infChartDomain_eq_compl_origin]
  exact (some_ne_inf p _).symm

theorem unitDiskDomain_union_infChartDomain :
    domain (fiberValuation p) 1 [1, coord p] ∪ domain (fiberValuation p) (coord p) [1, coord p] =
      Set.univ := by
  rw [unitDiskDomain_eq_compl_inf, infChartDomain_eq_compl_origin]
  ext x
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases h : x = infPoint p
  · right; subst h; exact (some_ne_inf p _).symm
  · left; exact h

end
end HigherToposTheory.GaussInfinityValuationErratum
