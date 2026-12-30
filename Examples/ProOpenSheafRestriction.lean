module

import HigherToposTheory.Chapter7.ProOpenSheafRestriction
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Examples for pro-open compact-open filters

Witnesses for `HigherToposTheory/Chapter7/ProOpenSheafRestriction.lean`, following the
acceptance control of Hub
[#4112](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112).

1. **Spec ℤ.** For a prime `p`, the compact opens containing some `D(n)` with `p ∤ n` form a
   compact-open filter `specZFilter p`. Its core is the two-point subspace `{(0), (p)}`
   (`mem_specZCore_iff`). The core is neither closed (`not_isClosed_specZCore`) nor open
   (`not_isOpen_specZCore`), so it is a genuinely pro-open subspace. The core moves with `p`:
   `(q) ∈ T_p ↔ q = p` (`primePoint_mem_specZCore_iff`). For a prime `q ≠ p` the stage `D(q)`
   belongs to the filter, while `D(p)` does not. However its trace on `T_p` is a nonempty proper
   compact open of `T_p`, the generic point (`basicOpen_p_trace`).
2. **The improper filter.** All compact opens form a filter whose core is empty
   (`improper_core`), instantiated on `Spec ℤ`.
3. **Simultaneous shrinking on `Bool × Bool`.** Two charts with distinct traces on the core both
   contain the extra point `(true, false)`. A single member of the filter removes this common
   point and makes the shrunk charts disjoint while keeping their traces
   (`moving_simultaneous_shrink`). This control is adapted from
   [Yonoha's patch-shrinking receiver](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4112#issuecomment-8031012843).
-/

open Set TopologicalSpace Topology PrimeSpectrum

namespace HigherToposTheory.ProOpenSheafRestriction.Examples

/-! ### Spec ℤ -/

section SpecZ

variable (p : ℕ) [hp : Fact p.Prime]

/-- The point `(q)` of `Spec ℤ` for a prime `q`. -/
noncomputable def primePoint (q : ℕ) (hq : q.Prime) : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(q : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hq)⟩

/-- The generic point `(0)` of `Spec ℤ`. -/
def zeroPoint : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩

theorem not_dvd_of_prime_ne {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) : ¬ (p : ℤ) ∣ (q : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h).symm

/-- The compact opens of `Spec ℤ` containing some `D(n)` with `p ∤ n`. -/
noncomputable def specZFilter : CompactOpenFilter (PrimeSpectrum ℤ) where
  carrier := {U | IsOpen U ∧ IsCompact U ∧ ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ (basicOpen n : Set _) ⊆ U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨univ, isOpen_univ, isCompact_univ, 1, fun h ↦
    hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h)), subset_univ _⟩
  inter_mem U hU V hV := by
    obtain ⟨hUo, hUc, n, hn, hnU⟩ := hU
    obtain ⟨hVo, hVc, m, hm, hmV⟩ := hV
    refine ⟨hUo.inter hVo, QuasiSeparatedSpace.inter_isCompact U V hUo hUc hVo hVc, n * m,
      fun h ↦ ?_, ?_⟩
    · rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h with h | h
      exacts [hn h, hm h]
    · rw [basicOpen_mul, Opens.coe_inf]
      exact inter_subset_inter hnU hmV
  mem_of_subset U hU V hVo hVc hUV := by
    obtain ⟨-, -, n, hn, hnU⟩ := hU
    exact ⟨hVo, hVc, n, hn, hnU.trans hUV⟩

theorem basicOpen_mem {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) :
    (basicOpen n : Set (PrimeSpectrum ℤ)) ∈ (specZFilter p).carrier :=
  ⟨(basicOpen n).isOpen, isCompact_basicOpen n, n, hn, Subset.rfl⟩

theorem mem_specZCore_iff' (x : PrimeSpectrum ℤ) :
    x ∈ (specZFilter p).core ↔ ∀ n : ℤ, ¬ (p : ℤ) ∣ n → n ∉ x.asIdeal := by
  rw [CompactOpenFilter.mem_core]
  refine ⟨fun h n hn ↦ (mem_basicOpen n x).mp (h _ (basicOpen_mem p hn)), ?_⟩
  rintro h U ⟨-, -, n, hn, hnU⟩
  exact hnU ((mem_basicOpen n x).mpr (h n hn))

/-- The core of `specZFilter p` is `{(0), (p)}`. -/
theorem mem_specZCore_iff (x : PrimeSpectrum ℤ) :
    x ∈ (specZFilter p).core ↔ x.asIdeal = ⊥ ∨ x.asIdeal = Ideal.span {(p : ℤ)} := by
  rw [mem_specZCore_iff']
  constructor
  · intro h
    let m := Submodule.IsPrincipal.generator x.asIdeal
    have hspan : Ideal.span {m} = x.asIdeal :=
      Submodule.IsPrincipal.span_singleton_generator x.asIdeal
    by_cases hm : m = 0
    · left
      rw [← hspan, hm, Ideal.span_singleton_eq_bot]
    · right
      have hmp : Prime m := (Ideal.span_singleton_prime hm).mp (hspan ▸ x.isPrime)
      have hdvd : (p : ℤ) ∣ m := by
        by_contra hd
        exact h m hd (hspan ▸ Ideal.mem_span_singleton_self m)
      rw [← hspan, Ideal.span_singleton_eq_span_singleton]
      exact ((Nat.prime_iff_prime_int.mp hp.out).associated_of_dvd hmp hdvd).symm
  · rintro (h | h) n hn
    · rw [h, Ideal.mem_bot]
      rintro rfl
      exact hn (dvd_zero _)
    · rw [h, Ideal.mem_span_singleton]
      exact hn

theorem zeroPoint_mem_specZCore : zeroPoint ∈ (specZFilter p).core :=
  (mem_specZCore_iff p _).mpr (Or.inl rfl)

/-- The point `(q)` lies in the core `T_p` exactly when `q = p`. -/
theorem primePoint_mem_specZCore_iff {q : ℕ} (hq : q.Prime) :
    primePoint q hq ∈ (specZFilter p).core ↔ q = p := by
  rw [mem_specZCore_iff]
  constructor
  · rintro (h | h)
    · have : (q : ℤ) ∈ (primePoint q hq).asIdeal := Ideal.mem_span_singleton_self _
      rw [h, Ideal.mem_bot] at this
      exact absurd (by exact_mod_cast this) hq.ne_zero
    · have := Ideal.span_singleton_eq_span_singleton.mp h
      rw [Int.associated_iff_natAbs] at this
      simpa using this
  · rintro rfl
    exact Or.inr rfl

/-- The core is not closed: it contains the generic point but not `(q)` for a prime `q ≠ p`. -/
theorem not_isClosed_specZCore : ¬ IsClosed (specZFilter p).core := by
  intro hc
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  have hspec : zeroPoint ⤳ primePoint q hq :=
    (le_iff_specializes _ _).mp (by change (⊥ : Ideal ℤ) ≤ _; exact bot_le)
  have := (primePoint_mem_specZCore_iff p hq).mp (hspec.mem_closed hc (zeroPoint_mem_specZCore p))
  omega

/-- The core is not open: every basic open neighbourhood of the generic point contains `(q)` for
infinitely many primes `q`. -/
theorem not_isOpen_specZCore : ¬ IsOpen (specZFilter p).core := by
  intro ho
  obtain ⟨_, ⟨f, rfl⟩, hf, hfT⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (zeroPoint_mem_specZCore p) ho
  have hf0 : f ≠ 0 := fun h ↦ (mem_basicOpen f zeroPoint).mp hf (by simp [zeroPoint, h])
  have ha : 0 < f.natAbs := Int.natAbs_pos.mpr hf0
  obtain ⟨q, hqle, hq⟩ := Nat.exists_infinite_primes (p * f.natAbs + 1)
  have hp2 := hp.out.two_le
  have hqf : ¬ (q : ℤ) ∣ f := fun h ↦ by
    have := Nat.le_of_dvd ha (Int.natCast_dvd.mp h)
    nlinarith
  have hmem : primePoint q hq ∈ basicOpen f :=
    (mem_basicOpen f _).mpr fun h ↦ hqf (Ideal.mem_span_singleton.mp h)
  have := (primePoint_mem_specZCore_iff p hq).mp (hfT hmem)
  subst this
  nlinarith

/-- For a prime `q ≠ p`, the stage `D(q)` belongs to the filter cutting out `T_p`. -/
theorem basicOpen_q_mem {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    (basicOpen (q : ℤ) : Set (PrimeSpectrum ℤ)) ∈ (specZFilter p).carrier :=
  basicOpen_mem p (not_dvd_of_prime_ne p hq hqp)

/-- `D(p)` is not a stage, since it misses `(p) ∈ T_p`. -/
theorem basicOpen_p_not_mem :
    (basicOpen (p : ℤ) : Set (PrimeSpectrum ℤ)) ∉ (specZFilter p).carrier := fun h ↦ by
  have := (specZFilter p).core_subset h ((primePoint_mem_specZCore_iff p hp.out).mpr rfl)
  exact (mem_basicOpen _ _).mp this (Ideal.mem_span_singleton_self _)

/-- The trace of `D(p)` on `T_p` is a compact open of `T_p` containing the generic point and
missing `(p)`. -/
theorem basicOpen_p_trace :
    let K : Set (specZFilter p).core := (↑) ⁻¹' (basicOpen (p : ℤ) : Set (PrimeSpectrum ℤ))
    IsOpen K ∧ IsCompact K ∧ ⟨zeroPoint, zeroPoint_mem_specZCore p⟩ ∈ K ∧
      ⟨primePoint p hp.out, (primePoint_mem_specZCore_iff p hp.out).mpr rfl⟩ ∉ K := by
  refine ⟨((specZFilter p).isOpen_isCompact_trace (basicOpen _).isOpen
    (isCompact_basicOpen _)).1, ((specZFilter p).isOpen_isCompact_trace (basicOpen _).isOpen
    (isCompact_basicOpen _)).2, ?_, ?_⟩
  · refine (mem_basicOpen _ _).mpr ?_
    simp only [zeroPoint, Ideal.mem_bot, Nat.cast_eq_zero]
    exact hp.out.ne_zero
  · exact fun h ↦ (mem_basicOpen _ _).mp h (Ideal.mem_span_singleton_self _)

/-- The core `T_p` is spectral. -/
example : SpectralSpace (specZFilter p).core := (specZFilter p).spectralSpace_core

end SpecZ

/-! ### The improper filter -/

/-- The improper filter of all compact opens. -/
def improper (X : Type*) [TopologicalSpace X] [QuasiSeparatedSpace X] :
    CompactOpenFilter X where
  carrier := {U | IsOpen U ∧ IsCompact U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2
  nonempty := ⟨∅, isOpen_empty, isCompact_empty⟩
  inter_mem U hU V hV := ⟨hU.1.inter hV.1, QuasiSeparatedSpace.inter_isCompact U V hU.1 hU.2 hV.1 hV.2⟩
  mem_of_subset _ _ _ hVo hVc _ := ⟨hVo, hVc⟩

theorem improper_core (X : Type*) [TopologicalSpace X] [SpectralSpace X] :
    (improper X).core = ∅ :=
  (improper X).empty_mem_iff.mp ⟨isOpen_empty, isCompact_empty⟩

/-- On `Spec ℤ` the improper filter has empty core. -/
example : (improper (PrimeSpectrum ℤ)).core = ∅ := improper_core _

/-! ### Simultaneous shrinking on `Bool × Bool` -/

section Moving

local instance : SpectralSpace (Bool × Bool) where
  __ := PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_opens
    fun U _ ↦ U.toFinite.isCompact

/-- The core: the two points with first coordinate `false`. -/
def boolCore : Set (Bool × Bool) := {x | x.1 = false}

/-- The compact opens containing `boolCore`. -/
def boolFilter : CompactOpenFilter (Bool × Bool) where
  carrier := {U | IsOpen U ∧ IsCompact U ∧ boolCore ⊆ U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨univ, isOpen_univ, isCompact_univ, subset_univ _⟩
  inter_mem U hU V hV := ⟨hU.1.inter hV.1, (U ∩ V).toFinite.isCompact, subset_inter hU.2.2 hV.2.2⟩
  mem_of_subset _ hU _ hVo hVc hUV := ⟨hVo, hVc, hU.2.2.trans hUV⟩

theorem boolFilter_core : boolFilter.core = boolCore := by
  refine Subset.antisymm (boolFilter.core_subset ⟨isOpen_discrete _, boolCore.toFinite.isCompact,
    Subset.rfl⟩) fun x hx ↦ boolFilter.mem_core.mpr fun U hU ↦ hU.2.2 hx

/-- Two charts with distinct traces on the core, both containing the extra point `(true, false)`. -/
def chart (i : Bool) : Set (Bool × Bool) := {x | (x.1 = false ∧ x.2 = i) ∨ x = (true, false)}

theorem chart_inter_core (i : Bool) : chart i ∩ boolCore = {(false, i)} := by
  ext ⟨a, b⟩
  cases a <;> cases b <;> cases i <;> simp [chart, boolCore]

theorem chart_overlap : (true, false) ∈ chart false ∩ chart true := by simp [chart]

/-- A single member `U` of the filter removes the common extra point of the two charts, so that
the shrunk charts are disjoint, while their traces on the core are unchanged. -/
theorem moving_simultaneous_shrink :
    ∃ U ∈ boolFilter.carrier,
      chart false ∩ U ∩ boolCore = {(false, false)} ∧
      chart true ∩ U ∩ boolCore = {(false, true)} ∧
      (chart false ∩ U) ∩ (chart true ∩ U) = ∅ ∧ (true, false) ∉ U := by
  have htrace : ∀ _ : Unit, (⋂ i ∈ ({false, true} : Finset Bool), chart i) ∩ boolFilter.core ⊆
      (∅ : Set (Bool × Bool)) := by
    intro _ x hx
    rw [boolFilter_core] at hx
    have h0 : x ∈ chart false ∩ boolCore := ⟨by simpa using (mem_iInter₂.mp hx.1) false, hx.2⟩
    have h1 : x ∈ chart true ∩ boolCore := ⟨by simpa using (mem_iInter₂.mp hx.1) true, hx.2⟩
    rw [chart_inter_core, mem_singleton_iff] at h0 h1
    simp [h0] at h1
  obtain ⟨U, hU, -, htr, hQ⟩ := boolFilter.exists_mem_simultaneous_shrink chart
    (fun _ ↦ isOpen_discrete _) (fun i ↦ (chart i).toFinite.isCompact)
    (fun _ : Unit ↦ ({false, true} : Finset Bool)) (fun _ ↦ ∅) (fun _ ↦ isOpen_empty)
    (fun _ ↦ isCompact_empty) htrace
  rw [boolFilter_core] at htr
  have hcut : (chart false ∩ U) ∩ (chart true ∩ U) = ∅ := by
    refine subset_empty_iff.mp fun x hx ↦ hQ () ⟨false, by simp⟩ ?_
    simp only [mem_iInter]
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    exacts [hx.1, hx.2]
  refine ⟨U, hU, (htr false).trans (chart_inter_core false),
    (htr true).trans (chart_inter_core true), hcut, fun hu ↦ ?_⟩
  have : (true, false) ∈ (chart false ∩ U) ∩ (chart true ∩ U) :=
    ⟨⟨chart_overlap.1, hu⟩, ⟨chart_overlap.2, hu⟩⟩
  rw [hcut] at this
  exact this

end Moving

end HigherToposTheory.ProOpenSheafRestriction.Examples
