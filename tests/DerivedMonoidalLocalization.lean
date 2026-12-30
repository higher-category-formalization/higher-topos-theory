module

import HigherToposTheory

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory
open HigherToposTheory.EnrichedModel

universe v u o

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [ModelCategory V]
  [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

open DerivedMonoidalLocalization

-- Changing base uses the original enriched functor, with no cofibrancy on the Hom objects.
example {C D : EnrichedCat.{v, u, o} V} (F : EnrichedFunctor V C D) (x y : C) :
    (transport (homotopyBase V) F).map x y = (weakEquivalences V).Q.map (F.map x y) := rfl

-- The canonical lax comparison is invertible on actual cofibrant tensors.
example (X Y : V) [IsCofibrant X] [IsCofibrant Y] :
    IsIso (Functor.LaxMonoidal.μ (homotopyBase V) (X ⊗ Y) (𝟙_ V)) := inferInstance
