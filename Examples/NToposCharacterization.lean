module

import HigherToposTheory.Chapter6.NToposCharacterization
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `NToposCharacterization` (HTT Theorem 6.4.1.5)

The `1`-topos `τ≤0 spaces.{0}` of discrete spaces satisfies condition (4) of HTT
Theorem 6.4.1.5: its small colimits are universal, it is equivalent to a `1`-category, and its
monomorphisms form a local class. In particular monomorphisms of discrete spaces are stable under
pullback and under small coproducts.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NToposCharacterization

/-- Monomorphisms of discrete spaces are stable under pullback and small coproducts, and
`τ≤0 spaces.{0}` is equivalent to a `1`-category. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    (∃ (D : SSet.{1}) (f : D ⟶ (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1})),
        IsNCategory ((1 : ℕ) : ℤ) D ∧ SimplicialMap.IsCategoricalEquivalence f) ∧
      IsPullbackStableArrowClass
        (truncatedArrows (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) (1 : ℕ)) ∧
      IsCoproductStableArrowClass.{1, 0}
        (truncatedArrows (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) (1 : ℕ)) :=
  let h := htt6415_two_imp_four_truncatedObjects isInfinityTopos_spaces.{0} 1
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

end HigherToposTheory.Examples.NToposCharacterization
