module

import HigherToposTheory.Chapter7.PadicExactHomogeneousCochains
import HigherToposTheory.Chapter7.PadicContinuousH2
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! The actual first short exact sequence of an injective presentation
remains short exact on the explicit abelian stalk. -/

noncomputable section

open CategoryTheory Limits TopRep HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandExactPoint

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def coefficient : DiscreteIntegralRep 2 :=
  ⟨integralTrivialRep 2, inferInstance, fun a => by
    change Continuous (fun _ : ℤ_[2] => a)
    exact continuous_const⟩

private abbrev F := (discreteIntegralToAbelianSheaf 2).obj coefficient

private def S : ShortComplex (Sheaf (wielandTopology 2) AddCommGrpCat.{0}) :=
  ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)

/-- The actual exact stalk functor carries the first sequence of the native
injective presentation of the integral coefficient to a short exact sequence. -/
example : (S.map (abelianStalkUnderlyingAbelian 2)).ShortExact := by
  apply abelianStalkUnderlyingAbelian_map_shortExact S
  change (ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F)) (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel (Injective.ι F) }

/-- The reconstructed orbit function of the integral unit is genuinely
nonzero at the group identity. -/
example : ((discreteIntegralCoindInvariantEvaluation coefficient).symm (1 : ℤ)).val 1 = (1 : ℤ) :=
  (discreteIntegralCoindInvariantEvaluation coefficient).apply_symm_apply (1 : ℤ)

/-- Coinduction of the original stalk short exact sequence of the injective
presentation also gives an actual short exact sequence. -/
example : (S.map (abelianSheafToDiscreteIntegralRep 2 ⋙ discreteIntegralCoind₁ 2 ⋙
    discreteIntegralUnderlyingAbelian 2)).ShortExact := by
  apply abelianStalkCoindUnderlying_map_shortExact S
  change (ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel (Injective.ι F) }

/-- The native homogeneous cochain complexes of the original injective
presentation of the integral abelian sheaf form a short exact sequence in
every degree, with their actual differentials. -/
example : (S.map (abelianSheafToDiscreteIntegralRep 2 ⋙
    underlyingDiscreteHomogeneousCochains 2)).ShortExact := by
  apply abelianStalkHomogeneousCochains_shortExact S
  change (ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition _)).ShortExact
  exact { exact := ShortComplex.exact_cokernel (Injective.ι F) }

end HigherToposTheory.Examples.WielandExactPoint
