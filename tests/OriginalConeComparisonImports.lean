module

import HigherToposTheory.Chapter4.ConeRepresentablePresheaves
import HigherToposTheory.Chapter4.DiscretePresheafLimit
import HigherToposTheory.Chapter4.NativeInjectiveLimit
import HigherToposTheory.Chapter5.CoherentForwardHomTriangle

open HigherToposTheory

example : List Lean.Name :=
  [``StrictEnrichedCocone.representableLeg_value,
   ``DiscreteIndex.enrich_chain,
   ``DiscreteIndex.enrich_cocone_compatibility,
   ``DiscreteIndex.enrich_cone_compatibility,
   ``DiscreteIndex.enrichTransformation_component,
   ``DiscreteIndex.diagramEquivalence,
   ``DiscreteIndex.injectiveFibrations_iff_restrict,
   ``DiscreteIndex.projectiveCofibrations_iff_restrict,
   ``DiscreteIndex.strictLimitIso_hom_π,
   ``DiscreteIndex.strictCone_lift_geometric_iff,
   ``exists_nativeProjectivePresheafModel,
   ``exists_nativeInjectivePresheafReplacement,
   ``SimplicialPresheaf.nativeStrictLimit_weakEquivalence_iff_of_replacements,
   ``coherentNerveRightMappingToHom_postcompose,
   ``enrichedHomPostcompose_ulift,
   ``isIso_geometric_rightMappingSpacePostcompose,
   ``ForwardHomTriangle.evaluatedPostcompose]
