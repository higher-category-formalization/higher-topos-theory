module

import HigherToposTheory

/-! Public root import tests for `HigherToposTheory.Chapter5.AccessibleCoproducts`
(HTT Lemma 5.4.7.1 and Definition 5.4.2.1). -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Cardinal Simplicial

universe u v w

example {A : Type u} (C : A → SSet.{max u v}) [∀ α : A, (C α).Quasicategory] :
    IsAccessibleQuasicategory.{u, max u v} (∐ C) ↔
      ∀ α : A, IsAccessibleQuasicategory.{u, max u v} (C α) :=
  isAccessibleQuasicategory_sigmaObj_iff C

example {A : Type u} (C : A → SSet.{max u v}) [∀ α : A, (C α).Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} (∐ C) κ ↔
      ∀ α : A, IsKappaAccessibleQuasicategory.{max u v, u, u} (C α) κ :=
  isKappaAccessibleQuasicategory_sigmaObj_iff C hκ

example {A : Type u} [IsEmpty A] (C : A → SSet.{max u v}) :
    IsAccessibleQuasicategory.{u, max u v} (∐ C) :=
  isAccessibleQuasicategory_empty C

example {A : Type u} [IsEmpty A] (C : A → SSet.{max u v})
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaAccessibleQuasicategory.{max u v, u, u} (∐ C) κ :=
  isKappaAccessibleQuasicategory_empty C hκ

example {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{u}}
    (h : IsIndKappaAccessible.{u} C κ) :
    IsKappaAccessibleQuasicategory.{u + 1, u, u} C κ :=
  h.isKappaAccessibleQuasicategory

example {C : SSet.{u + 1}} [C.Quasicategory] (h : IsIndAccessible.{u} C) :
    IsAccessibleQuasicategory.{u, u + 1} C :=
  h.isAccessibleQuasicategory
