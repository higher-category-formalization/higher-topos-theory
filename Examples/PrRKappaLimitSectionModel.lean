import Examples.CompactlyGeneratedCategories
import HigherToposTheory.Chapter5.PrRKappaLimitSectionModel

/-!
# Examples for the Cartesian-section model of limits in `Pr^R_κ` (HTT Proposition 5.5.7.6)

1. **Representatives of compact objects, one universe up.** Let `X = nerve (ULift (Set (Fin 2)))`
   be the nerve of the four-element Boolean lattice (`Examples.CompactlyGeneratedCategories`), a
   compactly generated quasicategory in `SSet.{1}`. Its compact objects have a small set of
   representatives (`hasKappaCompactRepresentatives_of_isAccessible`), and so does its lift to
   `SSet.{2}` (`HasKappaCompactRepresentatives.ulift`). This is how the accessibility step
   reaches the Cartesian sections in the universe of `\widehat{Cat}_∞`.
2. **Proposition 5.5.7.6 at `κ = ω`.** Given Theorem 5.5.3.18 and Remark 5.4.7.13 in closure
   form, every small diagram in `Pr^R_ω` has a limit cone in `Pr^R_ω` which is a limit cone in
   `\widehat{Cat}_∞`, and the limit of a small diagram in `Pr^R_ω` is `ω`-accessible.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PrRKappaLimitSectionModel

open HigherToposTheory.Examples.CompactlyGeneratedCategories

/-- The compact objects of `X` have a small set of representatives. -/
theorem hasCompactRepresentatives_X :
    HasKappaCompactRepresentatives.{0, 1} X Cardinal.aleph0 :=
  hasKappaCompactRepresentatives_of_isAccessible isCompactlyGenerated_X.1.1 _

/-- The compact objects of the lift of `X` to `SSet.{2}` have a small set of representatives. -/
theorem hasCompactRepresentatives_ulift_X :
    HasKappaCompactRepresentatives.{0, 2} ((SSet.uliftFunctor.{2, 1}).obj X) Cardinal.aleph0 :=
  HasKappaCompactRepresentatives.ulift.{0, 1} hasCompactRepresentatives_X

/-- **HTT Proposition 5.5.7.6 at `κ = ω`**, from Theorem 5.5.3.18 and Remark 5.4.7.13 in closure
form: small diagrams in `Pr^R_ω` have limit cones in `Pr^R_ω` which are limit cones in
`\widehat{Cat}_∞`. -/
example (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} Cardinal.aleph0))
    {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
    (p : K ⟶ (largePrRKappa.{u} Cardinal.aleph0 : SSet.{u + 2})) :
    ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶
        (largePrRKappa.{u} Cardinal.aleph0 : SSet.{u + 2}),
      simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c ∧
        IsLimitDiagram (c ≫ (largePrRKappa.{u} Cardinal.aleph0).ι) := by
  obtain ⟨hlim, hpres⟩ :=
    largePrRKappa_hasSmallLimits_and_preserves_of_closure Cardinal.isRegular_aleph0 hPrR hFilt
  obtain ⟨c, hcp, hc⟩ := hlim p
  exact ⟨c, hcp, hc, hpres c hc⟩

/-- The limit in `\widehat{Cat}_∞` of a small diagram in `Pr^R_ω` is `ω`-accessible, from
Theorem 5.5.3.18 and Remark 5.4.7.13 in closure form. -/
example (hPrR : IsClosedUnderSmallLimitDiagrams prR.{u})
    (hFilt : IsClosedUnderSmallLimitDiagrams (largeCatKappaFiltered.{u} Cardinal.aleph0)) :
    LimitOfPrRKappaIsKappaAccessible.{u} Cardinal.aleph0 :=
  limitOfPrRKappaIsKappaAccessible_of_closure Cardinal.isRegular_aleph0 hPrR hFilt

end HigherToposTheory.Examples.PrRKappaLimitSectionModel
