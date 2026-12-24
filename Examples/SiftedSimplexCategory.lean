import HigherToposTheory.Chapter5.SiftedSimplexCategory
import HigherToposTheory.Chapter6.OrdinarySimplicialObjects

/-!
Examples for HTT Lemma 5.5.8.4 and the criterion `isSifted_nerve_iff` for nerves.
-/

open CategoryTheory Limits HigherToposTheory
open scoped Simplicial

universe u

namespace SiftedSimplexCategoryTests

/-! ### With Proposition 5.5.8.7 -/

-- `N(Δ)ᵒᵖ` is sifted, hence weakly contractible.
example : IsWeaklyContractible (nerve SimplexCategory).op :=
  isSifted_op_nerve_simplexCategory.isWeaklyContractible

-- The same holds in every universe for the Chapter 6 model `simplexCategoryNerve` of `N(Δ)`.
example : IsWeaklyContractible (simplexCategoryNerve.{u}).op :=
  isSifted_op_nerve_asSmall_simplexCategory.isWeaklyContractible

/-! ### Categories with a terminal object -/

-- `⦋0⦌` is terminal in `Δ`, so `N(Δ)` is sifted as well as `N(Δ)ᵒᵖ`.
example : HigherToposTheory.IsSifted (nerve SimplexCategory) :=
  isSifted_nerve_of_isTerminal SimplexCategory.isTerminalZero

/-! ### The converse of Proposition 5.5.8.7 fails -/

-- The walking span `b ← a → c` has the initial object `a`, so its nerve is weakly
-- contractible. No object receives maps from both `b` and `c`, so the comma category of the
-- diagonal at `(b, c)` is empty and its nerve has no vertex. The nerve is not sifted.
example : IsWeaklyContractible (nerve WalkingSpan) ∧
    ¬ HigherToposTheory.IsSifted (nerve WalkingSpan) := by
  refine ⟨isWeaklyContractible_nerve_of_isInitial (c := WalkingSpan.zero)
    (IsInitial.ofUniqueHom (fun j ↦ Option.casesOn j (𝟙 _) WidePushoutShape.Hom.init)
      (fun _ _ ↦ Subsingleton.elim _ _)), fun h ↦ ?_⟩
  obtain ⟨x⟩ := (((isSifted_nerve_iff _).1 h).2 (WalkingSpan.left, WalkingSpan.right)).nonempty
  obtain ⟨_, r, f, g⟩ := nerveEquiv x
  obtain ⟨⟩ : WidePushoutShape.Hom WalkingSpan.left r := f
  obtain ⟨⟩ : WidePushoutShape.Hom WalkingSpan.right WalkingSpan.left := g

end SiftedSimplexCategoryTests
