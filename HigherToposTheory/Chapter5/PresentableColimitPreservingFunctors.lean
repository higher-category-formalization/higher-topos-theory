module

public import HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability

import HigherToposTheory.Chapter5.PresentableJoyalPullbacks

/-!
# Unconditional presentability of `Fun^L(C, D)` and `Fun^{L,L}(C × C', D)`

Completes [HTT Proposition 5.5.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=486)
(April 9, 2017, printed p. 468) and the internal-hom presentability clause of
[HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(printed p. 469) unconditionally for arbitrary presentable ∞-categories
`C, C', D : SSet.{u + 1}`, by discharging the `AccessibleJoyalPullbackStatement.{u, u + 1}`
premise of `HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability` via
`HigherToposTheory.accessibleJoyalPullbackStatement_inAmbient.{u, 0}`
([HTT Proposition 5.4.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=462)).

## Main results

- `isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors`:
  **HTT Proposition 5.5.3.8** in literal `Ind_κ` form (`IsIndAccessible ∧ AdmitsSmallColimits`).
- `isPresentableQuasicategory_colimitPreservingFunctors`:
  **HTT Proposition 5.5.3.8** in `IsPresentableQuasicategory` form.
- `isIndAccessible_and_admitsSmallColimits_funLL`:
  unconditional internal-hom closure in `Pr^L` for `funL C D`, `funL C' (funL C D)`, and
  `funLL C C' D` (HTT Remark 5.5.3.9).
- `isPresentableQuasicategory_funL` and `isPresentableQuasicategory_funLL`:
  `IsPresentableQuasicategory` forms for `funL` and `funLL`.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.ColimitPreservingFunctorPresentability
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.LiteralColimitPreservingPresentability

universe u

namespace HigherToposTheory.PresentableColimitPreservingFunctors

noncomputable section

/-- **HTT Proposition 5.5.3.8.** For any presentable ∞-categories `C, D : SSet.{u + 1}`
(in literal `Ind_κ` form, HTT Definitions 5.4.2.1 & 5.5.0.1), the full subcategory
`Fun^L(C, D) = colimitPreservingFunctors C D ⊆ Fun(C, D)` of small-colimit-preserving
functors is presentable. -/
theorem isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    IsIndAccessible.{u} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) ∧
      AdmitsSmallColimits.{u, u + 1} (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) :=
  isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors_of_joyalPullback
    accessibleJoyalPullbackStatement_inAmbient.{u, 0} hC hD

/-- **HTT Proposition 5.5.3.8.** For any presentable ∞-categories `C, D : SSet.{u + 1}`,
the full subcategory `Fun^L(C, D) = colimitPreservingFunctors C D ⊆ Fun(C, D)` of
small-colimit-preserving functors is presentable. -/
theorem isPresentableQuasicategory_colimitPreservingFunctors
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1}
      (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}) := by
  let : (colimitPreservingFunctors.{u, u + 1} C D : SSet.{u + 1}).Quasicategory :=
    colimitPreservingFunctors_quasicategory C D
  exact isPresentableQuasicategory_iff_isIndAccessible.2
    (isIndAccessible_and_admitsSmallColimits_colimitPreservingFunctors
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC)
      (isPresentableQuasicategory_iff_isIndAccessible.1 hD))

/-- **HTT Remark 5.5.3.9 (internal-hom presentability, literal `Ind_κ` form).** For any
presentable ∞-categories `C, C', D : SSet.{u + 1}`, the ∞-categories `Fun^L(C, D)`,
`Fun^L(C', Fun^L(C, D))`, and `Fun^{L,L}(C × C', D)` are all presentable. -/
theorem isIndAccessible_and_admitsSmallColimits_funLL
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hC : IsIndAccessible.{u} C ∧ AdmitsSmallColimits.{u, u + 1} C)
    (hC' : IsIndAccessible.{u} C' ∧ AdmitsSmallColimits.{u, u + 1} C')
    (hD : IsIndAccessible.{u} D ∧ AdmitsSmallColimits.{u, u + 1} D) :
    (IsIndAccessible.{u} (funL.{u, u + 1} C D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C D : SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
          SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funL.{u, u + 1} C' (funL.{u, u + 1} C D : SSet.{u + 1}) :
          SSet.{u + 1})) ∧
      (IsIndAccessible.{u} (funLL.{u, u + 1} C C' D : SSet.{u + 1}) ∧
        AdmitsSmallColimits.{u, u + 1} (funLL.{u, u + 1} C C' D : SSet.{u + 1})) :=
  isIndAccessible_and_admitsSmallColimits_funLL_of_joyalPullback
    accessibleJoyalPullbackStatement_inAmbient.{u, 0} hC hC' hD

/-- **HTT Proposition 5.5.3.8 (`funL` alias).** For any presentable ∞-categories
`C, D : SSet.{u + 1}`, `funL C D` is presentable. -/
theorem isPresentableQuasicategory_funL
    {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1} (funL.{u, u + 1} C D : SSet.{u + 1}) := by
  let : (funL.{u, u + 1} C D : SSet.{u + 1}).Quasicategory := quasicategory_funL C D
  exact isPresentableQuasicategory_iff_isIndAccessible.2
    (isIndAccessible_and_admitsSmallColimits_funLL
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC)
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC)
      (isPresentableQuasicategory_iff_isIndAccessible.1 hD)).1

/-- **HTT Remark 5.5.3.9 (`funLL` presentability).** For any presentable ∞-categories
`C, C', D : SSet.{u + 1}`, `funLL C C' D` is presentable. -/
theorem isPresentableQuasicategory_funLL
    {C C' D : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hC' : IsPresentableQuasicategory.{u, u + 1} C')
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    IsPresentableQuasicategory.{u, u + 1} (funLL.{u, u + 1} C C' D : SSet.{u + 1}) := by
  let : (funLL.{u, u + 1} C C' D : SSet.{u + 1}).Quasicategory := quasicategory_funLL C C' D
  exact isPresentableQuasicategory_iff_isIndAccessible.2
    (isIndAccessible_and_admitsSmallColimits_funLL
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC)
      (isPresentableQuasicategory_iff_isIndAccessible.1 hC')
      (isPresentableQuasicategory_iff_isIndAccessible.1 hD)).2.2

end

end HigherToposTheory.PresentableColimitPreservingFunctors
