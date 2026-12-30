module

import HigherToposTheory

-- Concrete moving and degree-bounded witnesses are in Examples/RealizationPrismDegree.lean.
example : List Lean.Name :=
  [``HigherToposTheory.RealizationConnectivity.PrismSupply.sliceMap,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.restrictedInclusion,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.componentIso,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isIso_pointedTotalMap_of_rightAnodyne,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isIso_initial_of_restrict,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.yonedaEquiv_symm_arrowVertexEdge,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.pointEdge_prism,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isIso_initial_of_isEquivalenceEdge,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.rightAnodyne_terminalIdentity,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.rightAnodyne_sliceTerminal,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isIso_restrictedInclusion,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.weak_app,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.sliceTerminal_indexIso_degree,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.vertexEdge_indexIso_eq_arrowVertexEdge,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.vertexEdge_indexIso_eq_functionSpaceVertexEquiv,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.strictArrow_weak,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.strictArrow_weak_degree,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isNConnective_apex,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isNConnective_apex_of_degree,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.areHomotopic_augmentation_realizationEdge,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.exists_weightedComparison_augmented,
   ``HigherToposTheory.RealizationConnectivity.PrismSupply.isNConnective_augmentation_spaces]
