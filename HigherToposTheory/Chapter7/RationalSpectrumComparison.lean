module

public import HigherToposTheory.Chapter7.QuotientSeminormSpectrum

/-!
# Rational loci and dense fractions in bounded seminorm spectra

If the image of a denominator is invertible and the elements whose denominators can be
cleared are dense, agreement of two seminorms on the source determines them on the target.
The bounded spectrum pulls back by a closed embedding when the target control on differences
is bounded above by the distance. For rational chart relations the image is contained
in the prescribed locus, and an evaluation on a prequotient gives the converse via the
quotient spectrum theorem.

Adapted from Yonoha's native handoff in
[Hub #3788](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3788#issuecomment-7978088116).
The comparison uses the public bounded-spectrum and quotient-control APIs.
-/

@[expose] public section

open Set Topology

namespace HigherToposTheory.BoundedSpectrum

universe u v w i p f

section Denominators

variable {A : Type v} {B : Type w} [Ring A] [Ring B]

/-- The elements whose denominators can be cleared by a power of the designated image.
For a localization followed by completion, this is the subring containing the coefficient
ring and the fractions with denominator a power of the designated element. -/
def cleared (ρ : A →+* B) (g : A) : Set B :=
  {b | ∃ (n : ℕ) (a : A), b * (ρ g)^n = ρ a}

/-- Image coefficients lie in the elements with cleared denominators. -/
theorem mem_cleared_coeff (ρ : A →+* B) (g a : A) : ρ a ∈ cleared ρ g :=
  ⟨0, a, by simp⟩

end Denominators

section FractionSubring

variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]

/-- The elements with cleared denominators form a subring, whether or not the original
denominator can be inverted in the source. -/
def clearedSubring (ρ : A →+* B) (g : A) : Subring B where
  carrier := cleared ρ g
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨n, a, hx⟩ ⟨m, b, hy⟩
    refine ⟨n + m, a * g ^ m + b * g ^ n, ?_⟩
    rw [add_mul, pow_add, map_add, map_mul, map_mul, map_pow, map_pow]
    calc
      x * (ρ g ^ n * ρ g ^ m) + y * (ρ g ^ n * ρ g ^ m) =
          (x * ρ g ^ n) * ρ g ^ m + (y * ρ g ^ m) * ρ g ^ n := by ring
      _ = ρ a * ρ g ^ m + ρ b * ρ g ^ n := by rw [hx, hy]
  mul_mem' := by
    rintro x y ⟨n, a, hx⟩ ⟨m, b, hy⟩
    refine ⟨n + m, a * b, ?_⟩
    rw [pow_add, map_mul]
    calc
      x * y * (ρ g ^ n * ρ g ^ m) = (x * ρ g ^ n) * (y * ρ g ^ m) := by ring
      _ = ρ a * ρ b := by rw [hx, hy]
  neg_mem' := by
    rintro x ⟨n, a, hx⟩
    exact ⟨n, -a, by rw [neg_mul, hx, map_neg]⟩

@[simp]
theorem mem_clearedSubring (ρ : A →+* B) (g : A) (b : B) :
    b ∈ clearedSubring ρ g ↔ b ∈ cleared ρ g := Iff.rfl

@[simp]
theorem mem_clearedSubring_coeff (ρ : A →+* B) (g a : A) : ρ a ∈ clearedSubring ρ g :=
  mem_cleared_coeff ρ g a

/-- Each ratio satisfying the rational chart relation has cleared denominator. -/
theorem mem_clearedSubring_ratio (ρ : A →+* B) {g f : A} {r : B}
    (h : ρ g * r = ρ f) : r ∈ clearedSubring ρ g :=
  ⟨1, f, by simpa [mul_comm] using h⟩

end FractionSubring

section Spectra

variable {K : Type u} {A : Type v} {B : Type w} [Ring K] [Ring A] [Ring B]
variable {ι : K →+* A} {j : K →+* B} {absK : K → ℝ} {N : Control A} {M : Control B}

/-- The evaluation of a bounded multiplicative seminorm is continuous if the control on
differences is bounded by the distance. This follows from the existing `sub_dist` estimate. -/
theorem continuous_point [PseudoMetricSpace B] (q : Points j absK M)
    (hcontrol : ∀ x y : B, M.value (x-y) ≤ dist x y) : Continuous q.val := by
  refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (((sub_dist q.property.1 y x).trans
    ((bounded_iff_dominated q.property.1 M).mp q.property.2 _)).trans (hcontrol y x)) hy

/-- An invertible element has nonzero seminorm. -/
theorem Laws.ne_zero_of_unit {q : B → ℝ} (l : Laws j absK q) {b : B} (hu : IsUnit b) :
    q b ≠ 0 := by
  obtain ⟨u, rfl⟩ := hu
  have h : q (↑u : B) * q (↑(u⁻¹) : B) = 1 := by rw [← l.mul, Units.mul_inv, l.one]
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

/-- Pullback of seminorms is injective when the image of the denominator is invertible, the
fraction subring is dense, and all target seminorms are continuous. -/
theorem rationalPull_injective [TopologicalSpace B] (ρ : A →+* B) (g : A)
    (fac : ρ.comp ι = j) (hρ : BoundedMap N M ρ)
    (u : IsUnit (ρ g)) (hd : Dense (cleared ρ g)) (hc : ∀ q : Points j absK M, Continuous q.val) :
    Function.Injective (pull (absK := absK) ρ fac hρ) := by
  intro p q h
  have eq (a : A) : p.val (ρ a) = q.val (ρ a) :=
    congrArg (fun z : Points ι absK N => z.val a) h
  apply Subtype.ext
  apply Continuous.ext_on hd (hc p) (hc q)
  rintro b ⟨n, a, ha⟩
  have hmul (t : Points j absK M) : t.val b * (t.val (ρ g))^n = t.val (ρ a) := by
    rw [← t.property.1.pow, ← t.property.1.mul, ha]
  exact mul_right_cancel₀ (pow_ne_zero n (q.property.1.ne_zero_of_unit u))
    (by rw [← eq g, hmul p, eq a, eq g, hmul q])

/-- A dense-fraction map of controlled rings pulls back their bounded spectra by a closed
embedding. Continuity of target points follows from the metric-control bound. -/
theorem rationalPull_closedEmbedding [PseudoMetricSpace B] (ρ : A →+* B) (g : A)
    (fac : ρ.comp ι = j) (hρ : BoundedMap N M ρ)
    (u : IsUnit (ρ g)) (hd : Dense (cleared ρ g))
    (hcontrol : ∀ x y : B, M.value (x-y) ≤ dist x y) :
    IsClosedEmbedding (pull (absK := absK) ρ fac hρ) := by
  let := (compact_t2 j absK M).1
  exact (pull (absK := absK) ρ fac hρ).continuous.isClosedEmbedding
    (rationalPull_injective ρ g fac hρ u hd fun q => continuous_point q hcontrol)

/-- The rational locus where the denominator does not vanish and bounds the numerators. -/
def rationalLocus {I : Type i} (ι : K →+* A) (v : K → ℝ) (N : Control A)
    (g : A) (f : I → A) : Set (Points ι v N) :=
  {p | p.val g ≠ 0 ∧ ∀ i, p.val (f i) ≤ p.val g}

/-- Pullback is contained in the rational locus if the prescribed ratios satisfy the
relations and have bounded powers in the target. -/
theorem pull_mem_rational {I : Type i} (ρ : A →+* B) (fac : ρ.comp ι = j)
    (hρ : BoundedMap N M ρ) {g : A} (hg : IsUnit (ρ g)) {f : I → A} (r : I → B)
    (rel : ∀ i, ρ g * r i = ρ (f i))
    (hbound : ∀ i, ∃ C : ℝ, ∀ n : ℕ, M.value (r i ^ n) ≤ C)
    (q : Points j absK M) : pull ρ fac hρ q ∈ rationalLocus ι absK N g f := by
  refine ⟨q.property.1.ne_zero_of_unit hg, fun i => ?_⟩
  change q.val (ρ (f i)) ≤ q.val (ρ g)
  rw [← rel i, q.property.1.mul]
  apply mul_le_of_le_one_right (q.property.1.nonneg _)
  apply powerBounded_le_one q.property.1 M q.property.2
  obtain ⟨C, hC⟩ := hbound i
  exact ⟨C, fun x hx => by obtain ⟨n, rfl⟩ := hx; exact hC n⟩

end Spectra

section Evaluation

variable {K : Type u} {A : Type v} {B : Type w} {P : Type p} {F : Type f}
  [Ring K] [Ring A] [Ring B] [Ring P] [Ring F]
  {ι : K →+* A} {j : K →+* B} {absK : K → ℝ} {N : Control A} {M : Control B}

/-- An evaluation in a field (or more generally a ring equipped with a normalized
multiplicative seminorm) extends an original point across a quotient chart when it is
contractive on the prequotient, kills its relation ideal, and agrees on the coefficients.
The existing quotient comparison handles approximation of the infimum without any assumption
that a norm-attaining representative exists. -/
theorem extends_via_evaluation (ιP : K →+* P) (ρ : A →+* B) (fac : ρ.comp ι = j)
    (hρ : BoundedMap N M ρ) (s : A →+* P) (t : P →+* B) (hcomp : t.comp s = ρ)
    (hbase : t.comp ιP = j) {G : Control P} (qt : QuotientControl t G M)
    (p : Points ι absK N) (e : P →+* F) {ιF : K →+* F} {nrm : F → ℝ}
    (l : Laws ιF absK nrm) (fe : e.comp ιP = ιF) (gauss : ∀ z, nrm (e z) ≤ G.value z)
    (kills : ∀ z, t z = 0 → e z = 0) (holds : ∀ a, nrm (e (s a)) = p.val a) :
    p ∈ Set.range (pull ρ fac hρ) := by
  let l' := l.comp e fe
  let z : Points ιP absK G := ⟨nrm ∘ e, l', (bounded_iff_dominated l' G).2 gauss⟩
  let zz : ↥(kernelLocus t ιP absK G) := ⟨z, fun a ha => by
    change nrm (e a) = 0
    rw [kills a ha, l.zero]⟩
  let q := (quotientHomeo hbase qt).symm zz
  have ev (b : P) : q.val (t b) = nrm (e b) := quotientHomeo_symm_apply hbase qt zz b
  refine ⟨q, Subtype.ext (funext fun a => ?_)⟩
  change q.val (ρ a) = p.val a
  rw [← hcomp, RingHom.comp_apply, ev, holds]

end Evaluation

section RationalHomeo

variable {K : Type u} {A : Type v} {B : Type w} [Ring K] [Ring A] [Ring B]
  {ι : K →+* A} {j : K →+* B} {absK : K → ℝ} {N : Control A} {M : Control B}
  [PseudoMetricSpace B] {I : Type i}
  (ρ : A →+* B) (fac : ρ.comp ι = j) (hρ : BoundedMap N M ρ)
  {g : A} (hg : IsUnit (ρ g)) (hd : Dense (cleared ρ g))
  (hcontrol : ∀ x y : B, M.value (x-y) ≤ dist x y)
  {f : I → A} (r : I → B) (rel : ∀ i, ρ g * r i = ρ (f i))
  (hbound : ∀ i, ∃ C : ℝ, ∀ n : ℕ, M.value (r i ^ n) ≤ C)

/-- If every point of the rational locus extends, pullback identifies the target spectrum
with precisely that locus. The dense-fraction argument gives uniqueness of the extension. -/
noncomputable def rationalPullHomeo
    (surj : ∀ p ∈ rationalLocus ι absK N g f, p ∈ Set.range (pull ρ fac hρ)) :
    Points j absK M ≃ₜ ↥(rationalLocus ι absK N g f) := by
  let pull' : C(Points j absK M, ↥(rationalLocus ι absK N g f)) :=
    ⟨fun q => ⟨pull ρ fac hρ q, pull_mem_rational ρ fac hρ hg r rel hbound q⟩,
      (pull ρ fac hρ).continuous.subtype_mk _⟩
  have inj : Function.Injective pull' := fun p q eq =>
    (rationalPull_closedEmbedding ρ g fac hρ hg hd hcontrol).injective (congrArg Subtype.val eq)
  have onto : Function.Surjective pull' := by
    intro p
    obtain ⟨q, eq⟩ := surj p.val p.property
    exact ⟨q, Subtype.ext eq⟩
  letI := (compact_t2 j absK M).1
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective pull' ⟨inj, onto⟩)
    pull'.continuous

/-- The forward map is exactly the original pullback. -/
@[simp]
theorem rationalPullHomeo_val
    (surj : ∀ p ∈ rationalLocus ι absK N g f, p ∈ Set.range (pull ρ fac hρ))
    (q : Points j absK M) :
    (rationalPullHomeo ρ fac hρ hg hd hcontrol r rel hbound surj q).val = pull ρ fac hρ q := by
  unfold rationalPullHomeo
  rfl

@[simp]
theorem rationalPullHomeo_eval
    (surj : ∀ p ∈ rationalLocus ι absK N g f, p ∈ Set.range (pull ρ fac hρ))
    (q : Points j absK M) (a : A) :
    (rationalPullHomeo ρ fac hρ hg hd hcontrol r rel hbound surj q).val.val a = q.val (ρ a) := by
  rw [rationalPullHomeo_val, pull_apply]

end RationalHomeo

end HigherToposTheory.BoundedSpectrum
