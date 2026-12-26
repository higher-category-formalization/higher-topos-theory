module

import HigherToposTheory.Chapter7.PointedConnectedObjectsInfinityTopos

/-!
A `module` import of `HigherToposTheory.Chapter7.PointedConnectedObjectsInfinityTopos` exposes both
parts of HTT Lemma 7.2.2.11 for an ∞-topos.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``eilenbergMacLaneGroupObjectsToGrp, ``eilenbergMacLaneGroupObjectsToGrp_ι,
    ``cechUnderlyingGroupoidConnectedPointedToGroupObjects_ι,
    ``IsInfinityTopos.isCategoricalEquivalence_connectedPointed_groupObjects,
    ``IsInfinityTopos.essImage_eilenbergMacLaneObjects_eq_groupObjects]

-- On homotopy categories, `p` is an equivalence from connected pointed objects to group objects.
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    letI := hX.connectivityAmbient.quasicategory
    (mapHomotopyCategory (cechUnderlyingGroupoidConnectedPointedToGroupObjects
      hX.connectivityAmbient)).IsEquivalence :=
  have := hX.connectivityAmbient.quasicategory
  hX.isCategoricalEquivalence_connectedPointed_groupObjects.isEquivalence_mapHomotopyCategory
