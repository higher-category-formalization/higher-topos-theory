module

public import HigherToposTheory.Chapter7.BoundedMultiplicativeSeminorms

import Mathlib.Topology.Order.Compact

/-!
# Quotient spectra of bounded multiplicative seminorms

A surjective ring homomorphism equips its target with the infimum of control values of all
representatives. The existing contravariant bounded pullback identifies the target spectrum
homeomorphically with the closed source locus vanishing on the kernel. The proof needs
arbitrarily close approximation to the infimum but no representative attaining it. A nilpotent
kernel imposes no further vanishing condition.

This is a prerequisite for the Berkovich-space description (B2) before HTT Proposition 7.3.6.10
(printed p. 784). It concerns the actual `BoundedSpectrum.Points` with pointwise topology and
requires neither an affinoid presentation nor completeness. The full analytic comparison and
the subsequent sheaf-theoretic theorem remain open.

Adapted from Yonoha's verified handoff in
[Hub #3750](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3750#issuecomment-7975971181),
reusing the actual Book spectrum, its pullback, and its residue-support congruence and nilpotent
lemmas.
-/

public section

open Set Topology

namespace HigherToposTheory.BoundedSpectrum

universe u v w

section Quotient

variable {K : Type u} {A : Type v} {B : Type w} [Ring K] [Ring A] [Ring B]
    {ι : K →+* A} {j : K →+* B} {absK : K → ℝ} {N : Control A} {M : Control B}

/-- Quotient controls are contractive on the original ring, and their values admit arbitrarily
close approximation by representatives. -/
structure QuotientControl (f : A →+* B) (N : Control A) (M : Control B) : Prop where
  contract : ∀ a, M.value (f a) ≤ N.value a
  approx : ∀ b ε, 0 < ε → ∃ a, f a = b ∧ N.value a < M.value b + ε

variable {f : A →+* B}

theorem QuotientControl.surj (h : QuotientControl f N M) : Function.Surjective f := by
  intro b
  obtain ⟨a, ha, _⟩ := h.approx b 1 zero_lt_one
  exact ⟨a, ha⟩

theorem QuotientControl.bdd (h : QuotientControl f N M) : BoundedMap N M f :=
  ⟨1, zero_le_one, fun a => by simpa using h.contract a⟩

/-- Points of the source spectrum vanishing on the kernel of the given ring map. -/
@[expose]
def kernelLocus (f : A →+* B) (ι : K →+* A) (absK : K → ℝ) (N : Control A) :
    Set (Points ι absK N) := {q | ∀ a, f a = 0 → q.val a = 0}

/-- The kernel-vanishing locus is closed in the topology of pointwise convergence. -/
theorem kernelLocus_closed : IsClosed (kernelLocus f ι absK N) := by
  have eq : kernelLocus f ι absK N =
      ⋂ a : {a : A // f a = 0}, {q : Points ι absK N | q.val a.val = 0} := by
    ext q
    simp only [kernelLocus, mem_ofPred_eq, mem_iInter]
    exact ⟨fun h a => h a.val a.property, fun h a ha => h ⟨a, ha⟩⟩
  rw [eq]
  exact isClosed_iInter fun a =>
    isClosed_eq ((continuous_apply a.val).comp continuous_subtype_val) continuous_const

/-- The kernel-vanishing condition makes values independent of representatives. -/
theorem equal_on_fibers (q : ↥(kernelLocus f ι absK N)) {a b : A} (hab : f a = f b) :
    q.val.val a = q.val.val b :=
  ResidueSupport.congr_value q.val.property.1
    (q.property (a - b) (by rw [map_sub, hab, sub_self]))

variable (F : f.comp ι = j) (h : QuotientControl f N M)

private noncomputable def rep (b : B) : A := (h.surj b).choose
private theorem rep_spec (b : B) : f (rep h b) = b := (h.surj b).choose_spec

private noncomputable def descendValue (q : ↥(kernelLocus f ι absK N)) (b : B) : ℝ :=
  q.val.val (rep h b)

private theorem descend_eval (q : ↥(kernelLocus f ι absK N)) (a : A) :
    descendValue h q (f a) = q.val.val a :=
  equal_on_fibers q (rep_spec h (f a))

/-- Descend a kernel-vanishing point along the quotient map using any representative.
The kernel-vanishing condition makes all representatives agree, and approximation of the
quotient control ensures the descended point is bounded. -/
noncomputable def descend (q : ↥(kernelLocus f ι absK N)) : Points j absK M := by
  have l := q.val.property.1
  let d := descendValue h q
  have ev : ∀ a, d (f a) = q.val.val a := descend_eval h q
  have ld : Laws j absK d := by
    refine ⟨fun b => l.nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← map_zero f, ev, l.zero]
    · rw [← map_one f, ev, l.one]
    · intro b c
      obtain ⟨a, rfl⟩ := h.surj b
      obtain ⟨x, rfl⟩ := h.surj c
      rw [← map_mul, ev, ev, ev, l.mul]
    · intro b
      obtain ⟨a, rfl⟩ := h.surj b
      rw [← map_neg, ev, ev, l.neg]
    · intro b c
      obtain ⟨a, rfl⟩ := h.surj b
      obtain ⟨x, rfl⟩ := h.surj c
      rw [← map_add, ev, ev, ev]
      exact l.ultra a x
    · intro c
      rw [← F, RingHom.comp_apply, ev, l.extBase]
  refine ⟨d, ld, (bounded_iff_dominated ld M).2 fun b => ?_⟩
  by_contra! lt
  obtain ⟨a, ha, lt_rep⟩ := h.approx b (d b - M.value b) (sub_pos.mpr lt)
  rw [add_sub_cancel] at lt_rep
  have bound : d b ≤ N.value a := by
    rw [← ha, ev]
    exact (bounded_iff_dominated l N).mp q.val.property.2 a
  exact (not_lt_of_ge bound) lt_rep

/-- Pullback of a bounded point, with codomain restricted to the kernel-vanishing locus. -/
def quotientPull : C(Points j absK M, ↥(kernelLocus f ι absK N)) where
  toFun q := ⟨pull f F h.bdd q, fun a ha => by
    change q.val (f a) = 0
    rw [ha, q.property.1.zero]⟩
  continuous_toFun := (pull f F h.bdd).continuous.subtype_mk _

/-- Pullback gives a homeomorphism onto the closed kernel-vanishing locus. -/
noncomputable def quotientHomeo : Points j absK M ≃ₜ ↥(kernelLocus f ι absK N) := by
  let e : Points j absK M ≃ ↥(kernelLocus f ι absK N) := {
    toFun := quotientPull F h
    invFun := descend F h
    left_inv := by
      intro q
      apply Subtype.ext
      funext b
      obtain ⟨a, rfl⟩ := h.surj b
      exact descend_eval h (quotientPull F h q) a
    right_inv := by
      intro q
      apply Subtype.ext
      apply Subtype.ext
      funext a
      exact descend_eval h q a
  }
  letI : CompactSpace (Points j absK M) := (compact_t2 j absK M).1
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (quotientPull F h).continuous

/-- The descended point has exactly the original value on every representative. -/
@[simp]
theorem descend_apply (q : ↥(kernelLocus f ι absK N)) (a : A) :
    (descend F h q).val (f a) = q.val.val a :=
  descend_eval h q a

@[simp]
theorem quotientPull_val (q : Points j absK M) :
    (quotientPull F h q).val = pull f F h.bdd q := by
  unfold quotientPull
  rfl

@[simp]
theorem quotientHomeo_apply (q : Points j absK M) (a : A) :
    (quotientHomeo F h q).val.val a = q.val (f a) := by
  unfold quotientHomeo quotientPull
  rfl

/-- The forward homeomorphism really is the existing contravariant bounded pullback. -/
@[simp]
theorem quotientHomeo_val (q : Points j absK M) :
    (quotientHomeo F h q).val = pull f F h.bdd q := by
  unfold quotientHomeo quotientPull
  rfl

/-- The image of the existing bounded pullback is exactly the closed kernel locus. -/
theorem range_pull_of_quotient : Set.range (pull f F h.bdd) = kernelLocus f ι absK N := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (quotientHomeo_val F h q) ▸ (quotientHomeo F h q).property
  · intro hp
    let target : ↥(kernelLocus f ι absK N) := ⟨p, hp⟩
    let q := (quotientHomeo F h).symm target
    refine ⟨q, ?_⟩
    rw [← quotientHomeo_val F h, Homeomorph.apply_symm_apply]

/-- The literal pullback to the source spectrum is a closed embedding. -/
theorem isClosedEmbedding_pull_of_quotient : IsClosedEmbedding (pull (absK := absK) f F h.bdd) := by
  have he : (pull f F h.bdd : Points j absK M → Points ι absK N) =
      Subtype.val ∘ quotientHomeo F h :=
    funext fun q ↦ (quotientHomeo_val F h q).symm
  rw [he]
  exact (kernelLocus_closed (f := f) (ι := ι) (absK := absK) (N := N)).isClosedEmbedding_subtypeVal.comp
    (quotientHomeo F h).isClosedEmbedding

/-- The inverse homeomorphism evaluates a representative independently of its choice. -/
@[simp]
theorem quotientHomeo_symm_apply (q : ↥(kernelLocus f ι absK N)) (a : A) :
    ((quotientHomeo F h).symm q).val (f a) = q.val.val a :=
  descend_eval h q a

/-- Nilpotent elements vanish at every bounded multiplicative seminorm. -/
theorem kills_nilpotent (q : Points ι absK N) {a : A} (ha : IsNilpotent a) : q.val a = 0 :=
  ResidueSupport.nil_eval q.property.1 ha

/-- A quotient with nilpotent kernel imposes no additional vanishing condition on points. -/
theorem kernelLocus_eq_univ_of_nil (hn : ∀ a, f a = 0 → IsNilpotent a) :
    kernelLocus f ι absK N = univ := by
  apply eq_univ_of_forall
  exact fun q a ha => kills_nilpotent q (hn a ha)

end Quotient

section Inf

variable {A : Type v} {B : Type w} {K : Type u} [Ring A] [Ring B] [Ring K]
    (N : Control A) (f : A →+* B) (s : Function.Surjective f)

private def liftValues (b : B) : Set ℝ := {t | ∃ a : A, f a = b ∧ N.value a = t}
include s in
private theorem liftValues_ne (b : B) : (liftValues N f b).Nonempty := by
  obtain ⟨a, ha⟩ := s b
  exact ⟨_, a, ha, rfl⟩

private theorem liftValues_bdd (b : B) : BddBelow (liftValues N f b) := by
  refine ⟨0, ?_⟩
  rintro t ⟨a, _, rfl⟩
  exact N.nonneg a

/-- The infimum of the control values of all representatives of an element. -/
noncomputable def infValue (b : B) : ℝ := sInf (liftValues N f b)

/-- Public description of the infimum, with no representative attainment hypothesis. -/
theorem infValue_eq_sInf (b : B) : infValue N f b =
    sInf {t : ℝ | ∃ a : A, f a = b ∧ N.value a = t} := by
  unfold infValue liftValues
  rfl

include s in
private theorem infValue_nonneg (b : B) : 0 ≤ infValue N f b :=
  le_csInf (liftValues_ne N f s b) (by rintro t ⟨a, _, rfl⟩; exact N.nonneg a)

private theorem infValue_le (a : A) : infValue N f (f a) ≤ N.value a :=
  csInf_le (liftValues_bdd N f _) ⟨a, rfl, rfl⟩

include s in
private theorem le_infValue_mul (b : B) {c x : ℝ} (hc : 0 ≤ c)
    (hx : ∀ a, f a = b → x ≤ N.value a * c) : x ≤ infValue N f b * c := by
  rcases hc.eq_or_lt with z | pos
  · obtain ⟨a, ha⟩ := s b
    simpa [← z] using hx a ha
  · apply (div_le_iff₀ pos).mp
    apply le_csInf (liftValues_ne N f s b)
    rintro t ⟨a, ha, rfl⟩
    exact (div_le_iff₀ pos).mpr (hx a ha)

/-- Equip any surjective ring image with the actual infimum-of-representatives control. -/
noncomputable def infControl : Control B where
  value := infValue N f
  nonneg := infValue_nonneg N f s
  mul_le b d := by
    apply le_infValue_mul N f s b (infValue_nonneg N f s d)
    intro a ha
    rw [mul_comm (N.value a)]
    apply le_infValue_mul N f s d (N.nonneg a)
    intro x hx
    rw [← ha, ← hx, ← map_mul, mul_comm (N.value x)]
    exact (infValue_le N f (a * x)).trans (N.mul_le a x)

/-- The infimum control satisfies contraction and arbitrary positive approximation. -/
theorem infQuotient : QuotientControl f N (infControl N f s) where
  contract := infValue_le N f
  approx b ε h := by
    have lt : sInf (liftValues N f b) < infValue N f b + ε := lt_add_of_pos_right _ h
    obtain ⟨t, ⟨a, ha, rfl⟩, ht⟩ := exists_lt_of_csInf_lt (liftValues_ne N f s b) lt
    exact ⟨a, ha, ht⟩

/-- The actual infimum-control spectrum identifies with the closed kernel locus. -/
noncomputable def infQuotientHomeo (ι : K →+* A) (v : K → ℝ) :
    Points (f.comp ι) v (infControl N f s) ≃ₜ ↥(kernelLocus f ι v N) :=
  quotientHomeo rfl (infQuotient N f s)

@[simp]
theorem infControl_value (b : B) : (infControl N f s).value b = infValue N f b := by
  unfold infControl
  rfl

@[simp]
theorem infQuotientHomeo_apply (ι : K →+* A) (absK : K → ℝ)
    (q : Points (f.comp ι) absK (infControl N f s)) (a : A) :
    (infQuotientHomeo N f s ι absK q).val.val a = q.val (f a) :=
  quotientHomeo_apply rfl (infQuotient N f s) q a

@[simp]
theorem infQuotientHomeo_symm_apply (ι : K →+* A) (absK : K → ℝ)
    (q : ↥(kernelLocus f ι absK N)) (a : A) :
    ((infQuotientHomeo N f s ι absK).symm q).val (f a) = q.val.val a :=
  quotientHomeo_symm_apply rfl (infQuotient N f s) q a

/-- Contraction and approximation characterize the infimum control pointwise. -/
theorem infControl_unique (M : Control B) (h : QuotientControl f N M) (b : B) :
    (infControl N f s).value b = M.value b := by
  apply le_antisymm
  · by_contra! lt
    obtain ⟨a, ha, hh⟩ := h.approx b ((infControl N f s).value b - M.value b) (sub_pos.mpr lt)
    rw [add_sub_cancel] at hh
    have lo := infValue_le N f a
    rw [ha] at lo
    exact (not_lt_of_ge lo) hh
  · apply le_csInf (liftValues_ne N f s b)
    rintro t ⟨a, rfl, rfl⟩
    exact h.contract a

end Inf

end HigherToposTheory.BoundedSpectrum
