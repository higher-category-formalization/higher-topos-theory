module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRestriction
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Restriction of `Type`-valued diagrams along a constant functor

For `V = A = Type`, with `Type` enriched over itself by internal homs, and `C = Fin 2` with the
order category structure enriched over `Type`, restriction along the constant functor
`p : Fin 2 → Fin 2` at `1` sends a diagram `F` to the constant diagram at `F(1)`. Restricting
twice along `p` is restricting once along `p ⋙ p = p`.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.DiagramCurrying

namespace HigherToposTheoryExamples.EnrichedRestriction

noncomputable section

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The order category `Fin 2`, enriched over `Type`. -/
instance : EnrichedCategory (Type) (Fin 2) := enrichedCategoryTypeOfCategory (Fin 2)

/-- The constant `Type`-enriched functor `Fin 2 → Fin 2` at `1`. -/
def constOne : EnrichedFunctor (Type) (Fin 2) (Fin 2) where
  obj _ := 1
  map _ _ := TypeCat.ofHom fun _ ↦ eId (Type) (1 : Fin 2) PUnit.unit
  map_id _ := by ext; exact Subsingleton.elim (α := (1 : Fin 2) ⟶ 1) _ _
  map_comp _ _ _ := by ext; exact Subsingleton.elim (α := (1 : Fin 2) ⟶ 1) _ _

/-- Restriction along the constant functor at `1` is the constant diagram at `F(1)`. -/
example (F : EnrichedFunctorCategory (Type) (Fin 2) (Type)) (x : Fin 2) :
    ((enrichedRestriction (Type) constOne).obj F).toEnrichedFunctor.obj x =
      F.toEnrichedFunctor.obj 1 :=
  rfl

/-- Restricting twice along the constant functor at `1` is restricting along `p ⋙ p`. -/
example : (enrichedRestriction (Type) constOne).comp (Type) (enrichedRestriction (Type) constOne) =
    enrichedRestriction (Type) (constOne.comp (Type) constOne) :=
  enrichedRestriction_comp constOne constOne

end

end HigherToposTheoryExamples.EnrichedRestriction
