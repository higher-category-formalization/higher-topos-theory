module

import HigherToposTheory.Chapter6.NToposGiraudShift
import HigherToposTheory.Chapter6.NToposCharacterization
import HigherToposTheory.Chapter6.PresentableNCategories
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `NToposGiraudShift` (HTT Proposition 6.4.4.9 (iv))

The `1`-topos `τ≤0 spaces.{0}` of discrete spaces satisfies condition (4) of HTT
Theorem 6.4.1.5 (`htt6415_two_imp_four_truncatedObjects`). By (4) ⇒ (6), which rests on the shift
argument for HTT Proposition 6.4.4.9 (iv), its coproducts are disjoint and its `1`-efficient
groupoid objects are effective.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NToposGiraudShift

/-- In `τ≤0 spaces.{0}`, coproducts are disjoint and every `1`-efficient groupoid object is
effective. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    DisjointCoproductPullback.HasDisjointCoproducts
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ∧
      ∀ U : SimplicialObjectIn (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}),
        IsNEfficientGroupoid 1 U → IsEffectiveGroupoid U :=
  let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let h := htt6415_two_imp_four_truncatedObjects isInfinityTopos_spaces.{0} 1
  let h' := htt6415_four_imp_six le_rfl
    (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1).isPresentableQuasicategory
    h.1 h.2.1 h.2.2
  ⟨h'.2.2.1, h'.2.2.2⟩

end HigherToposTheory.Examples.NToposGiraudShift
