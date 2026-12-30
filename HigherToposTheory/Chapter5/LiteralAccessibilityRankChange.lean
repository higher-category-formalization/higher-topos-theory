module

public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Raising the accessibility rank (HTT Proposition 5.4.2.9)

[HTT Proposition 5.4.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=444) (April 9, 2017,
printed p. 426): let `C` be a `κ`-accessible ∞-category. Then `C` is `τ`-accessible for every
regular cardinal `τ` with `κ ≪ τ`.

Here `κ`-accessible is the literal `Ind_κ`-presentation form of
[HTT Definition 5.4.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441)
(`IsIndKappaAccessible`), for a quasicategory `C : SSet.{u + 1}`, with small meaning `u`-small.
The relation `κ ≪ τ` of HTT Definition A.2.6.3 is `HasSharpCardinalBound κ τ`. As in the Book,
`τ` is a regular cardinal: Definition 5.4.2.1 only speaks of regular cardinals, and
`IsIndKappaAccessible C τ` records that `τ` is regular.

The proof transports `IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound` (the same
statement for condition (3) of HTT Proposition 5.4.2.2) along `isIndKappaAccessible_iff`.

## Main statements

* `IsIndKappaAccessible.of_hasSharpCardinalBound`: HTT Proposition 5.4.2.9.
* `IsIndKappaAccessible.of_succ_two_pow`: `C` is `(2 ^ μ)⁺`-accessible for every infinite
  `μ ≥ κ`, so a `κ`-accessible ∞-category is accessible at arbitrarily large regular cardinals.
-/

public section

open CategoryTheory

universe u

namespace HigherToposTheory

variable {C : SSet.{u + 1}} [C.Quasicategory] {κ τ : Cardinal.{u}}

/-- **HTT Proposition 5.4.2.9.** Let `C` be a `κ`-accessible ∞-category in the sense of
Definition 5.4.2.1. Then `C` is `τ`-accessible for every regular cardinal `τ` with `κ ≪ τ`. -/
theorem IsIndKappaAccessible.of_hasSharpCardinalBound (hC : IsIndKappaAccessible.{u} C κ)
    (hτ : τ.IsRegular) (hκτ : HasSharpCardinalBound κ τ) :
    IsIndKappaAccessible.{u} C τ :=
  isIndKappaAccessible_iff.2 ((isIndKappaAccessible_iff.1 hC).of_hasSharpCardinalBound hτ hκτ)

/-- A `κ`-accessible ∞-category is `(2 ^ μ)⁺`-accessible for every infinite cardinal `μ ≥ κ`. In
particular it is accessible at arbitrarily large regular cardinals. -/
theorem IsIndKappaAccessible.of_succ_two_pow (hC : IsIndKappaAccessible.{u} C κ)
    {μ : Cardinal.{u}} (hκμ : κ ≤ μ) (hμ : Cardinal.aleph0 ≤ μ) :
    IsIndKappaAccessible.{u} C (Order.succ (2 ^ μ)) :=
  hC.of_hasSharpCardinalBound
    (Cardinal.isRegular_succ (hμ.trans (Cardinal.cantor μ).le))
    (hasSharpCardinalBound_succ_two_pow hκμ hμ)

end HigherToposTheory
