module

import HigherToposTheory.Chapter5.SmallAccessibleIdempotentComplete

open CategoryTheory SSet
open HigherToposTheory

universe u

example : List Lean.Name :=
  [``HigherToposTheory.isKappaAccessibleQuasicategory_indObjects,
   ``HigherToposTheory.isAccessibleQuasicategory_indObjects,
   ``HigherToposTheory.isAccessibleQuasicategory_iff_isIdempotentComplete,
   ``HigherToposTheory.isAccessibleQuasicategory_ulift_iff_isIdempotentComplete,
   ``HigherToposTheory.exists_isSmallKappaContinuous_of_hasSmallKappaFilteredColimits,
   ``HigherToposTheory.exists_isSmallKappaContinuous_of_small_idempotentComplete,
   ``HigherToposTheory.exists_isKappaContinuous_of_small_idempotentComplete]

example (C : SSet.{u}) [C.Quasicategory] :
    (IsAccessibleQuasicategory.{u, u} C ↔ IsIdempotentComplete C) ∧
      (IsAccessibleQuasicategory.{u, u + 1} ((SSet.uliftFunctor.{u + 1, u}).obj C) ↔
        IsIdempotentComplete C) :=
  ⟨isAccessibleQuasicategory_iff_isIdempotentComplete C,
   isAccessibleQuasicategory_ulift_iff_isIdempotentComplete C⟩

example {C : SSet.{u}} [C.Quasicategory] {D : SSet.{u + 1}}
    (hIdem : IsIdempotentComplete C) (hD : IsAccessibleQuasicategory.{u, u + 1} D)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ D) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} f τ :=
  exists_isSmallKappaContinuous_of_small_idempotentComplete hIdem hD f

example {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (hIdem : IsIdempotentComplete C) (hD : IsAccessibleQuasicategory.{u, u} D)
    (f : C ⟶ D) :
    ∃ τ : Cardinal.{u}, IsKappaContinuous f τ :=
  exists_isKappaContinuous_of_small_idempotentComplete hIdem hD f
