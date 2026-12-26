module

import HigherToposTheory.Chapter6.TruncatedMorphismDescentClassifier
import HigherToposTheory.Chapter6.NToposUniversalColimits
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for clause (3) of HTT Theorem 6.4.4.5

In `τ≤1 spaces.{0}` the monomorphisms (`(-1)`-truncated morphisms) form a local class
(HTT Proposition 6.4.4.7). By (2) ⇒ (3) of HTT Theorem 6.4.4.5, the Cartesian fibration of
monomorphisms over `τ≤1 spaces.{0}` is classified by a limit-preserving functor to `Cat_∞`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.TruncatedMorphismDescentClassifier

open HigherToposTheory.TruncatedMorphismDescent

/-- The Cartesian fibration of monomorphisms over `τ≤1 spaces.{0}` is classified by a
limit-preserving functor `(τ≤1 spaces.{0})ᵒᵖ → Cat_∞`. -/
example :
    let : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    TruncatedCartesianFibrationClassifiedByLimitPreserving.{0, 1} (-1)
      (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}) :=
  let : (truncatedObjects (1 : ℤ) spaces.{0} : SSet.{1}).Quasicategory :=
    fullSubcategory_quasicategory _
  (isLocalMorphismClass_iff_truncatedCartesianFibrationClassifiedByLimitPreserving.{0, 1}
    (isInfinityTopos_spaces.{0}.admitsSmallColimits_truncatedObjects (by omega))
    (isInfinityTopos_spaces.{0}.hasSmallUniversalColimits_truncatedObjects (by omega)) (-1)).1
    (TruncatedLocalClasses.proposition_6_4_4_7_isLocalMorphismClass isInfinityTopos_spaces.{0} 1)

end HigherToposTheory.Examples.TruncatedMorphismDescentClassifier
