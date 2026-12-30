module

public import HigherToposTheory.Chapter7.QuotientSeminormSpectrum
public import Mathlib.Analysis.Normed.Group.Quotient

/-!
# The actual quotient seminorm and the spectrum of a quotient ring

Apply the closed-subspace comparison for bounded multiplicative seminorms to Mathlib's
seminormed commutative ring quotient. Its quotient seminorm is the infimum of the norms of
representatives. We use the two approximate-representative bounds already supplied by Mathlib,
without requiring that the infimum be attained. In particular the construction is available for
closed ideals of affinoid normed commutative rings and for nonseparated seminormed quotients.

This is a prerequisite for the analytic comparison preceding
[HTT Proposition 7.3.6.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=802)
([Hub #3750](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3750)).
-/

@[expose] public section

open Set Topology

universe u v

namespace HigherToposTheory.BoundedSpectrum

/-- The control given by the actual norm of a seminormed ring. -/
def normControl (R : Type v) [SeminormedRing R] : Control R where
  value r := ‖r‖
  nonneg := norm_nonneg
  mul_le := norm_mul_le

variable {R : Type v} [SeminormedCommRing R] {K : Type u} [Ring K]

/-- Mathlib's ideal quotient carries a contractive, approximable quotient control, by the
actual quotient norm inequalities. -/
theorem idealQuotientControl (I : Ideal R) :
    QuotientControl (Ideal.Quotient.mk I) (normControl R) (normControl (R ⧸ I)) where
  contract := Ideal.Quotient.norm_mk_le I
  approx _ _ hε := Ideal.Quotient.norm_mk_lt _ hε

/-- The control constructed from fiberwise infima is pointwise the actual Mathlib quotient
seminorm, without assuming that the ideal is closed. -/
theorem infControl_value_eq_idealQuotient_norm (I : Ideal R) (b : R ⧸ I) :
    (infControl (normControl R) (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).value b = ‖b‖ :=
  infControl_unique (normControl R) _ Ideal.Quotient.mk_surjective _ (idealQuotientControl I) b

/-- Membership of the kernel locus for the quotient map is exactly vanishing of the seminorm
on the ideal. -/
theorem mem_kernelLocus_ideal_iff (I : Ideal R) (ι : K →+* R) (vK : K → ℝ)
    (p : Points ι vK (normControl R)) :
    p ∈ kernelLocus (Ideal.Quotient.mk I) ι vK (normControl R) ↔ ∀ a ∈ I, p.val a = 0 := by
  exact ⟨fun h a ha ↦ h a (Ideal.Quotient.eq_zero_iff_mem.2 ha),
    fun h a ha ↦ h a (Ideal.Quotient.eq_zero_iff_mem.1 ha)⟩

/-- Actual seminorm spectrum of the ideal quotient, homeomorphic by pullback of multiplicative
seminorms to the closed kernel locus in the original spectrum. -/
noncomputable def idealQuotientHomeo (I : Ideal R) (ι : K →+* R) (vK : K → ℝ) :
    Points ((Ideal.Quotient.mk I).comp ι) vK (normControl (R ⧸ I)) ≃ₜ
      ↥(kernelLocus (Ideal.Quotient.mk I) ι vK (normControl R)) :=
  quotientHomeo rfl (idealQuotientControl I)

@[simp]
theorem idealQuotientHomeo_apply (I : Ideal R) (ι : K →+* R) (vK : K → ℝ)
    (p : Points ((Ideal.Quotient.mk I).comp ι) vK (normControl (R ⧸ I))) (a : R) :
    ((idealQuotientHomeo I ι vK p).val).val a = p.val (Ideal.Quotient.mk I a) :=
  quotientHomeo_apply rfl (idealQuotientControl I) p a

/-- Every ideal consisting of nilpotent elements is invisible to these spectra, even for a
nonseparated quotient seminorm. The homeomorphism is the actual quotient pullback. -/
noncomputable def nilpotentIdealQuotientHomeo (I : Ideal R) (ι : K →+* R) (vK : K → ℝ)
    (hI : ∀ a ∈ I, IsNilpotent a) :
    Points ((Ideal.Quotient.mk I).comp ι) vK (normControl (R ⧸ I)) ≃ₜ
      Points ι vK (normControl R) :=
  (idealQuotientHomeo I ι vK).trans
    ((Homeomorph.setCongr (kernelLocus_eq_univ_of_nil (f := Ideal.Quotient.mk I)
      (fun a ha ↦ hI a (Ideal.Quotient.eq_zero_iff_mem.1 ha)))).trans
      (Homeomorph.Set.univ _))

@[simp]
theorem nilpotentIdealQuotientHomeo_apply (I : Ideal R) (ι : K →+* R) (vK : K → ℝ)
    (hI : ∀ a ∈ I, IsNilpotent a)
    (p : Points ((Ideal.Quotient.mk I).comp ι) vK (normControl (R ⧸ I))) (a : R) :
    (nilpotentIdealQuotientHomeo I ι vK hI p).val a = p.val (Ideal.Quotient.mk I a) := by
  exact idealQuotientHomeo_apply I ι vK p a

end HigherToposTheory.BoundedSpectrum
