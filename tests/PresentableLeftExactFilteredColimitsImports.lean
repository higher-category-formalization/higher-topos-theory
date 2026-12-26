module

import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits

/-! Narrow-import regression test for
`HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits`. -/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.FunctorFilteredColimits

universe u

/-- An accessible left exact localization of an `n`-topos is accessible in the sense of HTT
Definition 5.4.2.1, and some colimit functor is left exact for each small filtered shape. -/
example {n : ℕ} {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsNTopos.{u, u + 1} n X) {L : X ⟶ X}
    (hL : IsLocalizationEndofunctor L) (hLex : IsLeftExact L) {κ : Cardinal.{u}}
    (hκ : IsSmallKappaContinuous.{u + 1, u, u} L κ) :
    IsIndAccessible.{u} (essentialImageSubcategory L : SSet.{u + 1}) ∧
      HasLeftExactFilteredColimits.{u + 1, u} (essentialImageSubcategory L : SSet.{u + 1}) := by
  have h := hX.isPresentableWithLeftExactFilteredColimits.essentialImageSubcategory hL hLex hκ
  have : (essentialImageSubcategory L : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact ⟨(isPresentableWithLeftExactFilteredColimits_iff_isIndAccessible.1 h).1.1,
    (isPresentableWithLeftExactFilteredColimits_iff_hasLeftExactFilteredColimits h.1).1 h⟩
