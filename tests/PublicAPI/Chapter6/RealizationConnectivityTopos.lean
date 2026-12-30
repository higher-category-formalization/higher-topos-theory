module

import HigherToposTheory

-- Moving degree-bounded witnesses in spaces and polymorphic presheaf ∞-topoi
-- are in Examples/RealizationConnectivityTopos.lean.
example : List Lean.Name :=
  [``HigherToposTheory.RealizationLocalization.recognizesRealizations,
   ``HigherToposTheory.RealizationLocalization.isNConnective_augmentation,
   ``HigherToposTheory.RealizationLocalization.isNConnective_zero_augmentation,
   ``HigherToposTheory.RealizationLocalization.isEffectiveEpimorphism_augmentation,
   ``HigherToposTheory.RealizationLocalization.isNConnective_augmentation_arrowVertexEdge,
   ``HigherToposTheory.RealizationLocalization.isNConnective_augmentation_presheaves]
