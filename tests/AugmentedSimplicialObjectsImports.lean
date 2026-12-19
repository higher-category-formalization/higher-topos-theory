module

import HigherToposTheory

/-! A public caller can construct and use the geometric realization predicate. -/

open HigherToposTheory

universe u

variable {C : SSet.{u}} {U : SimplicialObjectIn C} {V : AugmentedSimplicialObjectIn C}

example (hBase : V.forget = U) (hColimit : IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)) :
    IsGeometricRealization U V :=
  ⟨hBase, hColimit⟩

example (h : IsGeometricRealization U V) :
    V.forget = U ∧ IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V) :=
  ⟨h.1, h.2⟩
