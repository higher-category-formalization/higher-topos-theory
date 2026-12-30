module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramCurrying
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
Currying of enriched diagrams for `V = A = Type`, with `Type` enriched over itself by internal
homs, and `C = D = Fin 2` with the order category structure enriched over `Type`. A
`Type`-enriched functor `H : C ⊗ D → Type` curries to `D → Type^C`, `d ↦ H(-, d)`; its value at
`d` and then at `x` is `H(x, d)`, and uncurrying recovers `H`.
-/

open CategoryTheory MonoidalCategory HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.EnrichedModel.DiagramCurrying

namespace HigherToposTheoryExamples.EnrichedDiagramCurrying

noncomputable section

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- The order category `Fin 2`, enriched over `Type`. -/
instance : EnrichedCategory (Type) (Fin 2) := enrichedCategoryTypeOfCategory (Fin 2)

/-- The curried diagram at `d`, evaluated at `x`, is `H(x, d)`. -/
example (H : EnrichedFunctor (Type) (EnrichedTensor (Fin 2) (Fin 2)) (Type)) (x d : Fin 2) :
    ((curry H).obj d).toEnrichedFunctor.obj x = H.obj ⟨x, d⟩ := rfl

/-- Uncurrying the curried diagram gives back `H`. -/
example (H : EnrichedFunctor (Type) (EnrichedTensor (Fin 2) (Fin 2)) (Type)) :
    uncurry (curry H) = H :=
  uncurry_curry H

/-- Currying the uncurried family gives back `G`. -/
example (G : EnrichedFunctor (Type) (Fin 2) (EnrichedFunctorCategory (Type) (Fin 2) (Type))) :
    curry (uncurry G) = G :=
  curry_uncurry G

/-- On the diagram category, currying and uncurrying are mutually inverse on objects. -/
example (H : EnrichedFunctorCategory (Type) (EnrichedTensor (Fin 2) (Fin 2)) (Type)) :
    uncurryFunctor.obj (curryFunctor.obj H) = H :=
  uncurryFunctor_obj_curryFunctor_obj H

end

end HigherToposTheoryExamples.EnrichedDiagramCurrying
