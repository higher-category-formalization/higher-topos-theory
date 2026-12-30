module

import HigherToposTheory.Chapter6.TruncatedLocalityTransport
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `TruncatedLocalityTransport` (HTT Theorem 6.4.1.5, (2) ⇒ (4))

The identity of `τ≤0 spaces.{0}` is a categorical equivalence onto the `1`-topos of discrete
spaces, so `htt6415_two_imp_four` applies. Its conclusion includes that monomorphisms of discrete
spaces are stable under pullback. The transport lemma also identifies the truncated morphisms of
`τ≤0 spaces.{0}` with those whose image under the identity is truncated.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedLocalityTransport

/-- `τ≤0 spaces.{0}` satisfies (4) of HTT Theorem 6.4.1.5 through `htt6415_two_imp_four`; in
particular its monomorphisms are stable under pullback. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HasSmallUniversalColimits.{1, 0}
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) ∧
      IsPullbackStableArrowClass
        (truncatedArrows (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}) (1 : ℕ)) :=
  let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let h := htt6415_two_imp_four isInfinityTopos_spaces.{0} 1
    (categoricalEquivalences.of_isIso
      (𝟙 (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1})))
  ⟨h.1, h.2.2.1⟩

end HigherToposTheory.Examples.TruncatedLocalityTransport
