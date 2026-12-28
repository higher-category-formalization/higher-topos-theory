module

import HigherToposTheory.Chapter7.ConnectedAffineEtaleBasis
import Mathlib.RingTheory.Int.Basic

/-! A connected affine chart over the proper principal open `D(2)` of `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory
open HigherToposTheory.SmallEtaleLimitSite

namespace HigherToposTheory.Examples.ConnectedAffineEtaleBasis

noncomputable section

private abbrev base : Scheme := Spec (.of ℤ)

private abbrev twoOpen : base.Opens := PrimeSpectrum.basicOpen (2 : ℤ)

private def genericPrime : PrimeSpectrum ℤ := ⟨⊥, inferInstance⟩

private def primeTwo : PrimeSpectrum ℤ :=
  ⟨Ideal.span {(2 : ℤ)}, (Ideal.span_singleton_prime (by decide)).2 Int.prime_two⟩

private def genericOnOpen : twoOpen.toScheme :=
  ⟨genericPrime, (PrimeSpectrum.mem_basicOpen _ _).2 (by change (2 : ℤ) ∉ (⊥ : Ideal ℤ); simp)⟩

private abbrev openObject : base.Etale := Scheme.Etale.mk twoOpen.ι

set_option backward.isDefEq.respectTransparency false in
/-- The connected-affine receiver supplies an actual small-site chart containing the generic
point and missing the prime `(2)` after mapping to the base. -/
theorem exists_movingConnectedChart :
    ∃ (A : base.AffineEtale)
      (f : (inclusion base).obj ((affineInclusion base).obj A) ⟶ openObject),
      connectedAffine base ((affineInclusion base).obj A) ∧
      genericPrime ∈ Set.range (f.left ≫ twoOpen.ι) ∧
      primeTwo ∉ Set.range (f.left ≫ twoOpen.ι) := by
  have : IsLocallyNoetherian base := inferInstanceAs (IsLocallyNoetherian (Spec (.of ℤ)))
  obtain ⟨A, f, hA, x, hx⟩ := exists_connectedAffine_site_chart openObject genericOnOpen
  refine ⟨A, f, hA, ⟨x, congrArg twoOpen.ι hx⟩, ?_⟩
  rintro ⟨x, hx⟩
  have h : primeTwo ∈ (twoOpen : Set base) := hx ▸ (show twoOpen.ι (f.left x) ∈ twoOpen from (f.left x).2)
  exact (PrimeSpectrum.mem_basicOpen _ _).1 h (Ideal.subset_span (Set.mem_singleton _))

end

end HigherToposTheory.Examples.ConnectedAffineEtaleBasis
