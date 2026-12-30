module

import HigherToposTheory.Chapter7.NisnevichSite
import Mathlib.RingTheory.Etale.Field
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# An étale covering that fails the Nisnevich field-point test

The finite separable extension `ℂ/ℝ` induces a surjective étale morphism
of actual schemes. Its generated singleton sieve admits no factorization
of the identity-valued `ℝ`-point of `Spec ℝ`: a morphism from `Spec ℝ`
to `Spec ℂ` would give a ring homomorphism sending `I² = -1` to a
negative square in `ℝ`.
-/

open AlgebraicGeometry CategoryTheory HigherToposTheory.NisnevichSite

namespace HigherToposTheory.Examples.NisnevichSiteNegative

noncomputable section

abbrev realBase : Scheme := Spec (CommRingCat.of ℝ)
abbrev complexCover : Scheme := Spec (CommRingCat.of ℂ)

abbrev complexToReal : complexCover ⟶ realBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

abbrev complexSieve : Sieve realBase := Sieve.generate (Presieve.singleton complexToReal)

/-- The actual morphism of schemes is étale. -/
theorem complexToReal_etale : Etale complexToReal := by
  apply (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
  apply RingHom.etale_algebraMap.mpr
  exact ⟨Algebra.FormallyEtale.of_isSeparable ℝ ℂ,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

/-- The spectrum of `ℂ` has no literal `ℝ`-point. -/
theorem noRealPoint : IsEmpty (realBase ⟶ complexCover) := by
  refine ⟨fun g => ?_⟩
  let f : ℂ →+* ℝ := (Spec.preimage g).hom
  have h : f Complex.I * f Complex.I = -1 := by
    rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
  have hn := mul_self_nonneg (f Complex.I)
  linarith

/-- The actual singleton family generates a covering sieve for the étale topology. -/
theorem etaleCover : complexSieve ∈ Scheme.etaleTopology realBase := by
  apply Precoverage.generate_mem_toGrothendieck
  apply (Scheme.singleton_mem_precoverage_iff (P := @Etale) complexToReal).mpr
  refine ⟨?_, complexToReal_etale⟩
  intro x
  exact ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩

/-- Even a single arrow of the generated sieve with source `Spec ℝ` is impossible. -/
theorem not_realPoint_mem (f : realBase ⟶ realBase) : ¬ complexSieve.arrows f := by
  rintro ⟨Y, h, g, hg, _⟩
  cases hg
  exact noRealPoint.false h

/-- The identity-valued `ℝ`-point cannot lift through the generated sieve. -/
theorem not_nisnevichCover : complexSieve ∉ nisnevichTopology realBase := by
  intro h
  obtain ⟨Y, f, hf, s, hs⟩ :=
    fieldPoint_lifts_of_mem_nisnevichTopology h (𝟙 realBase)
  have hm := complexSieve.downward_closed hf s
  rw [hs] at hm
  exact not_realPoint_mem (𝟙 realBase) hm

/-- The example separates the two actual Grothendieck topologies. -/
theorem nisnevichTopology_lt_etaleTopology :
    nisnevichTopology.{0} < Scheme.etaleTopology := by
  refine lt_of_le_not_ge nisnevichTopology_le_etaleTopology ?_
  intro h
  exact not_nisnevichCover (h realBase etaleCover)

end

end HigherToposTheory.Examples.NisnevichSiteNegative
