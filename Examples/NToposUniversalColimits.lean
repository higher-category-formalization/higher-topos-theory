module

import HigherToposTheory.Chapter6.NToposUniversalColimits
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
Examples for HTT Proposition 6.4.4.6: colimits in an `n`-topos are universal.

The `(n - 1)`-truncated spaces form an `n`-topos (HTT Theorem 6.4.1.5, (2) ⇒ (3)), so colimits
there are universal. For `n = 0` these are the truth values `τ≤-1 𝒮`, a `0`-topos. For `n = 1` they
are the sets `τ≤0 𝒮`, a `1`-topos. In neither case is the colimit of the diagram in `𝒮` its
colimit in the truncated category, so universality is not inherited directly from `𝒮`.
-/

open CategoryTheory SSet
open HigherToposTheory

namespace NToposUniversalColimitsExamples

/-- Colimits of truth values, the `0`-topos `τ≤-1 𝒮`, are universal. -/
example : HasSmallUniversalColimits.{1, 0} (truncatedObjects (((0 : ℕ) : ℤ) - 1) spaces.{0}).toSSet :=
  (isInfinityTopos_spaces.isNTopos_truncatedObjects 0).hasSmallUniversalColimits

/-- Colimits of sets, the `1`-topos `τ≤0 𝒮`, are universal. -/
example : HasSmallUniversalColimits.{1, 0} (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0}).toSSet :=
  (isInfinityTopos_spaces.isNTopos_truncatedObjects 1).hasSmallUniversalColimits

/-- The direct form: colimits of `5`-truncated spaces are universal. -/
example :
    let : (truncatedObjects 5 spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    HasSmallUniversalColimits.{1, 0} (truncatedObjects 5 spaces.{0} : SSet.{1}) :=
  isInfinityTopos_spaces.hasSmallUniversalColimits_truncatedObjects (by norm_num)

end NToposUniversalColimitsExamples
