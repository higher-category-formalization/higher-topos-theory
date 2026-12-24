module

import HigherToposTheory.Chapter7.HomotopyGroupBasePoint

/-!
A `module` import of `HigherToposTheory.Chapter7.HomotopyGroupBasePoint` exposes the comparison of
the homotopy groups of pointed objects with iterated loop objects, including the base point.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsEquivalentArrow, ``SlicePullback.arrow, ``SlicePullback.isEquivalentArrow_map,
    ``isEquivalentArrow_constantPoint_iteratedLoopObject,
    ``areHomotopic_of_isEquivalentArrow_basePointEdge, ``IsSphereHomotopyGroupFamily,
    ``IsSphereHomotopyGroupFamily.isSphereHomotopyGroup,
    ``IsSphereHomotopyGroupFamily.exists_edge_basePointEdge,
    ``IsSphereHomotopyGroupFamily.isEquivalentArrow_iteratedLoopObject,
    ``IsInfinityTopos.exists_isSphereHomotopyGroupFamily, ``IsPointedHomotopyGroupFunctor,
    ``IsPointedHomotopyGroupFunctor.isEquivalentArrow_vertex,
    ``IsPointedHomotopyGroupFunctor.areHomotopic_iteratedLoopObject,
    ``IsInfinityTopos.isPointedHomotopyGroupFunctor_eilenbergMacLaneIteratedLoop,
    ``IsInfinityTopos.areHomotopic_eilenbergMacLaneIteratedLoop,
    ``IsInfinityTopos.isCategoricalEquivalence_homotopyGroupZero]

-- The relation on arrows is visible: it is an isomorphism of arrows in the homotopy category.
example {C : SSet.{u}} {a b a' b' : C _⦋0⦌} {f : Edge a b} {g : Edge a' b'}
    (h : IsEquivalentArrow f g) : Nonempty (HomotopyCategory.mk b ≅ HomotopyCategory.mk b') :=
  let ⟨_, j, _⟩ := h
  ⟨j⟩
