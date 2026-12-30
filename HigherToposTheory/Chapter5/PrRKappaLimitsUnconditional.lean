module

public import HigherToposTheory.Chapter5.PrRKappaLimitsAssembled
public import HigherToposTheory.Chapter5.PrRLimitsUnconditional

/-!
# HTT Proposition 5.5.7.6

[HTT Proposition 5.5.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=521) (April 9,
2017, printed p. 503):

> The ∞-category `Pr^R_κ` admits small limits, and the inclusion `Pr^R_κ ⊆ Ĉat∞` preserves small
> limits.

Here `κ` is a regular cardinal (Definition 5.5.7.5).

`largePrRKappa_hasSmallLimits_and_preserves_of_prR` reduces the statement to HTT Theorem 5.5.3.18
in closure form, which is `isClosedUnderSmallLimitDiagrams_prR`.

## Main declarations

* `admitsSmallLimits_largePrRKappa_and_preservesSmallLimits_ι`: **HTT Proposition 5.5.7.6**.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- **HTT Proposition 5.5.7.6.** Let `κ` be a regular cardinal. The ∞-category `Pr^R_κ` admits
small limits: every small diagram in `Pr^R_κ` extends to a limit diagram in `Pr^R_κ`. The
inclusion `Pr^R_κ ⊆ Ĉat∞` preserves small limits: it carries every small limit diagram of
`Pr^R_κ` to a limit diagram of `Ĉat∞`. -/
theorem admitsSmallLimits_largePrRKappa_and_preservesSmallLimits_ι
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    (∀ {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K]
      (p : K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2})),
      ∃ c : simplicialJoin (Δ[0] : SSet.{u + 2}) K ⟶ (largePrRKappa.{u} κ : SSet.{u + 2}),
        simplicialJoinInr _ K ≫ c = p ∧ IsLimitDiagram c) ∧
      PreservesSmallLimitDiagrams.{u} (largePrRKappa.{u} κ).ι :=
  largePrRKappa_hasSmallLimits_and_preserves_of_prR hκ isClosedUnderSmallLimitDiagrams_prR

end

end HigherToposTheory
