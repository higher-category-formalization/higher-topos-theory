module

import HigherToposTheory.Chapter6.TruncatedClassifierCriterion
import HigherToposTheory.Chapter6.TruncatedLocalityTransport
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `TruncatedClassifierCriterion` (HTT Theorem 6.4.1.5, (4) ⇔ (5))

The `1`-topos `τ≤0 spaces.{0}` of discrete spaces satisfies (4) of HTT Theorem 6.4.1.5, so by
`htt6415_four_iff_five` it satisfies the exact printed condition (5)
(`SatisfiesTruncatedClassifierCriterion 1`): for every regular cardinal `κ` above a threshold,
there is an object classifying the relatively `κ`-compact monomorphisms (`(-1)`-truncated
morphisms), with no sharpness or pullback-closure hypothesis. The sharp-rank form
`SatisfiesSharpTruncatedClassifierCriterion` also holds via `htt6415_four_iff_sharpFive`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedClassifierCriterion

/-- Discrete spaces satisfy the printed condition (5) of HTT Theorem 6.4.1.5 unconditionally. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    SatisfiesTruncatedClassifierCriterion 1
      (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) :=
  let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (htt6415_four_iff_five
    (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1).isPresentableQuasicategory).1
    (htt6415_two_imp_four_truncatedObjects isInfinityTopos_spaces.{0} 1)

/-- Discrete spaces also satisfy the sharp-rank form of condition (5) of HTT Theorem 6.4.1.5. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    SatisfiesSharpTruncatedClassifierCriterion 1
      (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) :=
  let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (htt6415_four_iff_sharpFive
    (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1).isPresentableQuasicategory).1
    (htt6415_two_imp_four_truncatedObjects isInfinityTopos_spaces.{0} 1)

end HigherToposTheory.Examples.TruncatedClassifierCriterion
