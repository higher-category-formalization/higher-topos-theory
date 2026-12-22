module

import HigherToposTheory.Chapter7.EilenbergMacLaneObjects

/-!
A `module` import of `HigherToposTheory.Chapter7.EilenbergMacLaneObjects` exposes its public
declarations and those on finite products of connective objects. The modules on limits in arrow
categories are only used in proofs.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowVertexOfEdge)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsEilenbergMacLaneObject, ``isEilenbergMacLaneObject_iff,
    ``isEilenbergMacLaneObject_arrowVertexOfEdge_iff, ``eilenbergMacLaneObjects,
    ``mem_eilenbergMacLaneObjects_iff, ``eilenbergMacLaneObjects_le_pointedObjects,
    ``ConnectivityAmbient.isLimitDiagram_comp_arrowEndpoint,
    ``ConnectivityAmbient.isEilenbergMacLaneObject_of_isProductDiagram,
    ``IsInfinityTopos.isEilenbergMacLaneObject_of_isProductDiagram,
    ``IsInfinityTopos.exists_isProductDiagram_eilenbergMacLaneObjects,
    ``IsInfinityTopos.isNConnectiveObject_of_isProductDiagram,
    ``IsInfinityTopos.exists_isProductDiagram_isNConnectiveObject]

-- The identity of a final object is an Eilenberg-MacLane object of every degree.
example {C : SSet.{u}} [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) (n : ℕ) :
    IsEilenbergMacLaneObject n (arrowVertexOfEdge (Edge.id t)) :=
  (isEilenbergMacLaneObject_arrowVertexOfEdge_iff _).2 ⟨ht,
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega),
    isNConnectiveObject_of_isFinal ht _⟩
