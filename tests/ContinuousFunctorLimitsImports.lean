module

import HigherToposTheory.Chapter5.ContinuousFunctorLimits

open CategoryTheory Opposite SSet LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory

-- A cone of continuous functors is a limit cone among them once it is one at each object.
example {C L : SSet.{1}} [FunctorToTypes.Small.{0} L] {κ : Cardinal.{2}}
    (hC : HasSmallKappaFilteredColimits.{1, 2, 0} C κ) (hL : HasCardinalLT L.N κ)
    (c : simplicialLeftCone L ⟶ (kappaContinuousSpaceFunctors.{0, 2, 0} C κ : SSet))
    (hc : ∀ x : C _⦋0⦌, IsLimitDiagram ((c ≫ (kappaContinuousSpaceFunctors.{0, 2, 0} C κ).ι) ≫
      evalAtVertex x spaces.{0})) : IsLimitDiagram c :=
  (isLimitDiagram_kappaContinuousSpaceFunctors_iff hC hL c).2
    (isLimitDiagram_functor_of_pointwise _ hc)

example : List Lean.Name :=
  [``IsKappaFiltered.isColimitDiagram_vertex_of_isLimitDiagram,
    ``IsSmallKappaContinuous.of_isLimitDiagram,
    ``mem_kappaContinuousSpaceFunctors_vertex,
    ``exists_limitDiagram_kappaContinuousSpaceFunctors]

end HigherToposTheory
