module

import HigherToposTheory.Chapter5.IndIdempotentCompletion

open CategoryTheory SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (IsKappaSmall toKanHomotopyCategory)
open scoped Simplicial

universe u v w

example : List Lean.Name :=
  [``HigherToposTheory.HasSmallKappaFilteredColimits.isIdempotentComplete,
   ``HigherToposTheory.isIdempotentCompletion_indYonedaEmbedding,
   ``HigherToposTheory.IsIdempotentCompletion.categoricalEquivalences_of_isIdempotentComplete,
   ``HigherToposTheory.isIdempotentComplete_ulift_iff,
   ``HigherToposTheory.categoricalEquivalences_indYonedaEmbedding_of_isIdempotentComplete,
   ``HigherToposTheory.exists_regular_categoricalEquivalences_indYonedaEmbedding]

example {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{u}}
    (hκReg : κ.IsRegular) (hτReg : τ.IsRegular)
    (hκ : Cardinal.aleph0 < κ) (hκτ : κ < τ)
    (hC : IsKappaSmall C τ)
    (hMap : ∀ x y : C _⦋0⦌, ∃ M : SSet.{u}, M.KanComplex ∧ IsKappaSmall M κ ∧
      Nonempty (toKanHomotopyCategory.obj M ≅
        toKanHomotopyCategory.obj (HigherToposTheory.rightMappingSpace x y))) :
    IsIdempotentCompletion (indYonedaEmbedding C τ hτReg) :=
  isIdempotentCompletion_indYonedaEmbedding hκReg hτReg hκ hκτ hC hMap

example (C : SSet.{u}) [C.Quasicategory] (κ₀ : Cardinal.{u}) (hIdem : IsIdempotentComplete C) :
    ∃ (τ : Cardinal.{u}) (hτ : τ.IsRegular),
      κ₀ ≤ τ ∧ Cardinal.aleph0 < τ ∧
      SSet.categoricalEquivalences (indYonedaEmbedding C τ hτ) :=
  exists_regular_categoricalEquivalences_indYonedaEmbedding C κ₀ hIdem
