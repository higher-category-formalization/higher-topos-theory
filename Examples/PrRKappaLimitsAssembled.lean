import HigherToposTheory.Chapter5.PrRKappaLimitsAssembled

/-!
# Examples for HTT Proposition 5.5.7.6 from HTT Propositions 5.5.3.3(1) and 5.5.3.17

1. **Proposition 5.5.7.6 at `κ = ω`.** Given HTT Propositions 5.5.3.3(1) and 5.5.3.17, every
   small diagram in `Pr^R_ω` has a limit cone in `Pr^R_ω` whose image in `\widehat{Cat}_∞` is a
   limit cone.
2. **Proposition 5.5.7.6 at `κ = ℵ₁`.** The same holds for the first uncountable cardinal, with
   Theorem 5.5.3.18 in closure form as the only input.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PrRKappaLimitsAssembled

/-- **HTT Proposition 5.5.7.6 at `κ = ω`**, from HTT Propositions 5.5.3.3(1) and 5.5.3.17: small
diagrams in `Pr^R_ω` have limit cones in `Pr^R_ω` which are limit cones in
`\widehat{Cat}_∞`. -/
example (h3 : PresentableFibrationClassification.{u}) (h17 : SectionPresentability.{u})
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (largePrRKappa.{u} Cardinal.aleph0 : SSet.{u + 2})) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶
        (largePrRKappa.{u} Cardinal.aleph0 : SSet.{u + 2}),
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c ∧
        IsLimitDiagram (c ≫ (largePrRKappa.{u} Cardinal.aleph0).ι) := by
  obtain ⟨hlim, hpres⟩ := largePrRKappa_hasSmallLimits_and_preserves_of_presentableFibrations
    Cardinal.isRegular_aleph0 h3 h17
  obtain ⟨c, hcp, hc⟩ := hlim p
  exact ⟨c, hcp, hc, hpres c hc⟩

/-- **HTT Proposition 5.5.7.6 at `κ = ℵ₁`**, from Theorem 5.5.3.18 in closure form: the inclusion
`Pr^R_{ℵ₁} ⊆ \widehat{Cat}_∞` preserves small limits. -/
example (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u}) :
    PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} (Cardinal.aleph 1)).ι :=
  (largePrRKappa_hasSmallLimits_and_preserves_of_prR (Cardinal.isRegular_aleph_one) hPrR).2

end HigherToposTheory.Examples.PrRKappaLimitsAssembled
