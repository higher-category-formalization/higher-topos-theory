import HigherToposTheory.Chapter5.LiteralAccessibilityRankChange
import Examples.LiteralAccessibility

/-!
# Examples for raising the accessibility rank (HTT Proposition 5.4.2.9)

* The nerve of the finite subsets of `ℕ` is accessible and does not have small colimits
  (`Examples.LiteralAccessibility`). Proposition 5.4.2.9 makes it `(2 ^ μ)⁺`-accessible for every
  sufficiently large infinite cardinal `μ`, so it is accessible at arbitrarily large regular
  cardinals.
* Every regular cardinal `τ` satisfies `ℵ₀ ≪ τ`, so an `ℵ₀`-accessible ∞-category is
  `τ`-accessible for every regular cardinal `τ`. For instance, spaces under an `ℵ₀`-compact space.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.LiteralAccessibilityRankChange

/-- The nerve of the finite subsets of `ℕ` is `(2 ^ μ)⁺`-accessible for all large infinite `μ`. -/
theorem nerve_finset_nat_isIndKappaAccessible_succ_two_pow :
    ∃ κ : Cardinal.{0}, ∀ μ : Cardinal.{0}, κ ≤ μ → Cardinal.aleph0 ≤ μ →
      IsIndKappaAccessible.{0} (nerve (ULift.{1} (Finset ℕ))) (Order.succ (2 ^ μ)) := by
  obtain ⟨κ, hκ⟩ := LiteralAccessibility.isIndAccessible_nerve (Finset ℕ)
  exact ⟨κ, fun _ hκμ hμ ↦ hκ.of_succ_two_pow hκμ hμ⟩

/-- Every regular cardinal `κ` satisfies `ℵ₀ ≪ κ`. -/
theorem hasSharpCardinalBound_aleph0 {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSharpCardinalBound Cardinal.aleph0 κ := by
  intro a ha b hb
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 hb
  by_cases ha₀ : a < Cardinal.aleph0
  · exact (Cardinal.power_lt_aleph0 ha₀ hb).trans_le hκ.aleph0_le
  · exact (Cardinal.power_nat_le (not_lt.1 ha₀)).trans_lt ha

/-- Spaces under an `ℵ₀`-compact space `x` form a `τ`-accessible ∞-category for every regular
cardinal `τ`. -/
theorem isIndKappaAccessible_spacesUnder_of_aleph0 (x : spaces.{u} _⦋0⦌)
    (hx : IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0 x) {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) :
    IsIndKappaAccessible.{u}
      (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) τ := by
  let := quasicategory_simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
  exact (LiteralAccessibility.isIndKappaAccessible_spacesUnder x hx
    Cardinal.isRegular_aleph0).1.of_hasSharpCardinalBound hτ (hasSharpCardinalBound_aleph0 hτ)

end HigherToposTheory.Examples.LiteralAccessibilityRankChange
