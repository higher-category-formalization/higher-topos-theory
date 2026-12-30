module

import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupLoopObjects` exposes the comparison of
the homotopy groups of pointed objects with iterated loop objects and the results of
`HigherToposTheory.Chapter7.IteratedLoopObjects` on fibres of sphere evaluations.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``iteratedLoopObject, ``IsCotensorEvaluation, ``basePointEdge, ``suspensionPoint,
    ``isPullbackObject_comp_loopObject, ``nonempty_iso_iteratedLoopObject,
    ``nonempty_iso_iteratedLoopObject_target, ``nonempty_iso_iteratedLoopObject_vertex,
    ``isTruncatedMorphism_sub_one_of_isFinal, ``isTruncatedObject_iteratedLoopObject_target,
    ``IsPointedSphereHomotopyGroup, ``IsInfinityTopos.exists_isPointedSphereHomotopyGroup,
    ``IsPointedSphereHomotopyGroup.exists_isSphereHomotopyGroup,
    ``IsPointedSphereHomotopyGroup.exists_edge_iteratedLoopObject,
    ``IsPointedSphereHomotopyGroup.nonempty_iso_of_isTruncatedObject,
    ``IsSphereHomotopyGroup.exists_edge_iteratedLoopObject,
    ``IsSphereHomotopyGroup.nonempty_iso_iteratedLoopObject,
    ``IsInfinityTopos.exists_sphereHomotopyGroup_eilenbergMacLaneObjects,
    ``eilenbergMacLaneToGroupObjects_iteratedLoopObject]

-- The iterated loop functor computes: in degree `2` it is the loop functor applied twice.
example {C : SSet.{u}} [C.Quasicategory] (hL : GroupoidResolution.HasZeroTruncationLimits C)
    (v : (pointedObjects C : SSet.{u}) _⦋0⦌) :
    (iteratedLoopObject C hL 2).app (op ⦋0⦌) v =
      (loopObject C hL).app (op ⦋0⦌) ((loopObject C hL).app (op ⦋0⦌) v) :=
  rfl
