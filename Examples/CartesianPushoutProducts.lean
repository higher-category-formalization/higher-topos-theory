module

import HigherToposTheory.Chapter3.CartesianPushoutProducts

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianPushoutProducts

private abbrev S : SSet.{0} := Δ[2]
private abbrev T : SSet.{0} := Δ[1]

private def hornOverTriangle :
    MarkedSSetOver.mk (flat.obj (Λ[2, 1] : SSet.{0})) (horn 2 1).ι ⟶
      MarkedSSetOver.mk (flat.obj S) (𝟙 S) :=
  Over.homMk (flat.map (horn 2 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private def boundaryOverEdge :
    MarkedSSetOver.mk (flat.obj (boundary 1 : SSet.{0})) (boundary 1).ι ⟶
      MarkedSSetOver.mk (flat.obj T) (𝟙 T) :=
  Over.homMk (flat.map (boundary 1).ι) (MarkedSSet.hom_ext (Category.comp_id _))

private theorem hornCofibration : cofibrations hornOverTriangle.left :=
  (cofibrations_iff _).2 (inferInstanceAs (Mono (horn.{0} 2 1).ι))

private theorem boundaryCofibration : cofibrations boundaryOverEdge.left :=
  (cofibrations_iff _).2 (inferInstanceAs (Mono (boundary.{0} 1).ι))

private theorem hornEquivalence : IsCartesianEquivalence hornOverTriangle :=
  isCartesianEquivalence_of_markedAnodyne hornOverTriangle
    (markedAnodyne_flat_map_horn_ι (by decide) (by decide))

-- An inner horn over the triangle and the boundary inclusion over the edge.
example : cofibrations (exteriorPushoutProduct hornOverTriangle boundaryOverEdge).ι.left ∧
    IsCartesianEquivalence (exteriorPushoutProduct hornOverTriangle boundaryOverEdge).ι :=
  let h := cartesian_pushoutProduct hornOverTriangle boundaryOverEdge hornCofibration
    boundaryCofibration
  ⟨h.1, h.2 (Or.inl hornEquivalence)⟩

-- With the triangle in the second factor, the input equivalence is on the right.
example : cofibrations (exteriorPushoutProduct boundaryOverEdge hornOverTriangle).ι.left ∧
    IsCartesianEquivalence (exteriorPushoutProduct boundaryOverEdge hornOverTriangle).ι :=
  let h := cartesian_pushoutProduct boundaryOverEdge hornOverTriangle boundaryCofibration
    hornCofibration
  ⟨h.1, h.2 (Or.inr hornEquivalence)⟩

end HigherToposTheory.Examples.CartesianPushoutProducts
