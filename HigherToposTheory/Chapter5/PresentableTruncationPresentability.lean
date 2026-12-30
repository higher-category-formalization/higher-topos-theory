module

public import HigherToposTheory.Chapter5.TruncationFunctorPresentability
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.TruncationReflection

/-!
# Presentability of `τ≤k C` and `Disc(C)` for presentable ∞-categories

[HTT Remark 5.5.6.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=516),
April 9, 2017, printed p. 498. Let `C` be a presentable ∞-category and `k ≥ -2`.
Then the full subcategory `τ≤k C` of `k`-truncated objects is presentable, and in
particular the ordinary category `Disc(C)` of discrete (`0`-truncated) objects of `C`
is a presentable (locally presentable) ordinary category in the sense of
[HTT Definition A.1.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=805).

This module discharges the truncation-reflection and accessibility hypotheses of
`HigherToposTheory.Chapter5.TruncationFunctorPresentability` unconditionally for
every presentable quasicategory `C : SSet.{max (u + 1) w}` using
[HTT Proposition 5.5.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=515)
(`TruncationReflection.exists_accessibleTruncationReflection`) and the equivalence
between the Book's and the Ind-presentation definitions of presentability
(`isPresentableQuasicategory_iff_isIndPresentableQuasicategory`).
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u w

namespace HigherToposTheory

/-- **HTT Remark 5.5.6.21 (first sentence).** For every presentable ∞-category `C`
and every `k ≥ -2`, the full subcategory `τ≤k C` of `k`-truncated objects is
presentable. -/
theorem IsPresentableQuasicategory.isPresentableQuasicategory_truncatedObjects
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {k : ℤ} (hk : -2 ≤ k) :
    IsPresentableQuasicategory.{u, max (u + 1) w}
      (truncatedObjects k C : SSet.{max (u + 1) w}) := by
  have hInd : IsIndPresentableQuasicategory.{u, w} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  have hD : IsIndPresentableQuasicategory.{u, w}
      (truncatedObjects k C : SSet.{max (u + 1) w}) :=
    (TruncationReflection.exists_accessibleTruncationReflection hk hInd).1
  exact (isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).2 hD

/-- **HTT Remark 5.5.6.21 (second sentence).** For every presentable ∞-category `C`,
the ordinary category `Disc(C)` of discrete (`0`-truncated) objects of `C` is a
presentable ordinary category in the sense of HTT Definition A.1.1.2. -/
theorem IsPresentableQuasicategory.isOrdinaryPresentable_discreteObjectsCategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsOrdinaryPresentable.{u} (discreteObjectsCategory C) :=
  TruncationFunctorPresentability.isOrdinaryPresentable_discreteObjectsCategory_of_isPresentableQuasicategory.{u, max (u + 1) w}
    (hC.isPresentableQuasicategory_truncatedObjects (k := 0) (by decide))

/-- **HTT Remark 5.5.6.21 (second sentence, Mathlib form).** For every presentable
∞-category `C`, the ordinary category `Disc(C)` of discrete (`0`-truncated) objects
of `C` is locally presentable. -/
theorem IsPresentableQuasicategory.isLocallyPresentable_discreteObjectsCategory
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    IsLocallyPresentable.{u} (discreteObjectsCategory C) :=
  TruncationFunctorPresentability.isLocallyPresentable_discreteObjectsCategory_of_isPresentableQuasicategory.{u, max (u + 1) w}
    (hC.isPresentableQuasicategory_truncatedObjects (k := 0) (by decide))

end HigherToposTheory
