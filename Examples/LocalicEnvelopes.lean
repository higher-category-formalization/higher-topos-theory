module

import HigherToposTheory.Chapter6.LocalicEnvelopes
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for `LocalicEnvelopes` (HTT Proposition 6.4.5.7)

The discrete spaces `τ≤0 𝒮` form a `1`-topos. By `IsNTopos.hasLocalicEnvelope` with `m = 1 < 2 = n`
they are the `0`-truncated objects of a `2`-topos `X`, and for the `2`-topos `Z = τ≤1 𝒮` of
`1`-truncated spaces the comparison `θ : Fun_*(Z, X) ⟶ Fun_*(τ≤0 Z, τ≤0 𝒮)` is an equivalence.
By `IsNTopos.hasInfinityLocalicEnvelope` the same holds with `n = ∞` and `Z = 𝒮`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.LocalicEnvelopes

/-- The `1`-topos of discrete spaces has a localic envelope among `2`-topoi, and `θ` is an
equivalence for the `2`-topos of `1`-truncated spaces. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (X : SSet.{1}) (hX : IsNTopos.{0, 1} 2 X)
      (f : (truncatedObjects (((1 : ℕ) : ℤ) - 1) X : SSet.{1}) ⟶
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}))
      (hf : categoricalEquivalences f),
      categoricalEquivalences (localicComparison 1
        (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 2) hX f hf) := by
  obtain ⟨X, hX, f, hf, h⟩ :=
    IsNTopos.hasLocalicEnvelope (by norm_num : 1 ≤ 2)
      (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1)
  exact ⟨X, hX, f, hf, h _ _⟩

/-- For `n = ∞`: the discrete spaces are the `0`-truncated objects of an ∞-topos `X`, and `θ` is an
equivalence for the ∞-topos `Z = 𝒮` of spaces. -/
example :
    let : (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}).Quasicategory :=
      fullSubcategory_quasicategory _
    ∃ (X : SSet.{1}) (hX : IsInfinityTopos.{0, 1} X)
      (f : (truncatedObjects (((1 : ℕ) : ℤ) - 1) X : SSet.{1}) ⟶
        (truncatedObjects (((1 : ℕ) : ℤ) - 1) spaces.{0} : SSet.{1}))
      (hf : categoricalEquivalences f),
      categoricalEquivalences (infinityLocalicComparison 1 isInfinityTopos_spaces.{0} hX f hf) := by
  obtain ⟨X, hX, f, hf, h⟩ :=
    IsNTopos.hasInfinityLocalicEnvelope (isInfinityTopos_spaces.{0}.isNTopos_truncatedObjects 1)
  exact ⟨X, hX, f, hf, h _ _⟩

end HigherToposTheory.Examples.LocalicEnvelopes
