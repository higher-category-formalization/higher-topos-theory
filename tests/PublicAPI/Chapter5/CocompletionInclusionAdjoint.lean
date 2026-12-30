module

import HigherToposTheory

open HigherToposTheory

-- Left adjoint to `Cat_∞^{𝒦'} ⊆ Cat_∞^{𝒦}` (HTT Definition 5.3.6.5 and Corollary 5.3.6.10)
example : List Lean.Name := [
  ``CocompletionInclusionAdjoint.quasicategoryLeftAdjoint_objIso_of_simplicialUniversalUnit,
  ``CocompletionInclusionAdjoint.exists_quasicategoryLeftAdjoint_of_simplicialUniversalUnits,
  ``CocompletionInclusionAdjoint.ColimitQuasicategory,
  ``CocompletionInclusionAdjoint.colimitPreservingHom,
  ``CocompletionInclusionAdjoint.mem_colimitPreservingHom_zero,
  ``CocompletionInclusionAdjoint.kanComplex_colimitPreservingHom,
  ``CocompletionInclusionAdjoint.colimitQuasicategoryEnrichedCategory,
  ``CocompletionInclusionAdjoint.catInfinityColimitSimplicial,
  ``CocompletionInclusionAdjoint.catInfinityColimit,
  ``CocompletionInclusionAdjoint.quasicategory_catInfinityColimit,
  ``CocompletionInclusionAdjoint.catInfinityColimitSimplicialInclusion,
  ``CocompletionInclusionAdjoint.catInfinityColimitInclusion,
  ``CocompletionInclusionAdjoint.catInfinityColimitSimplicialToCatInfinity,
  ``CocompletionInclusionAdjoint.catInfinityColimitToCatInfinity,
  ``CocompletionInclusionAdjoint.catInfinityColimitInclusion_comp_toCatInfinity,
  ``CocompletionInclusionAdjoint.catInfinityColimitInclusion_comp_toCatInfinity_assoc,
  ``CocompletionInclusionAdjoint.catInfinityColimitBotIso,
  ``CocompletionInclusionAdjoint.catInfinityColimitBotIso_hom,
  ``CocompletionInclusionAdjoint.colimitPreservingHomIso,
  ``CocompletionInclusionAdjoint.colimitPreservingHomIso_hom_comp,
  ``CocompletionInclusionAdjoint.colimitPreservingHomIso_hom_comp_assoc,
  ``CocompletionInclusionAdjoint.colimitDiagrams,
  ``CocompletionInclusionAdjoint.carriesToColimits_colimitDiagrams_iff,
  ``CocompletionInclusionAdjoint.functorsCarryingToColimits_colimitDiagrams,
  ``CocompletionInclusionAdjoint.colimitPreservingPoint,
  ``CocompletionInclusionAdjoint.colimitPreservingPoint_ι,
  ``CocompletionInclusionAdjoint.colimitPreservingPoint_ι_assoc,
  ``CocompletionInclusionAdjoint.simplicialGeometricWeakEquivalences_precompose_of_isFreeCocompletion,
  ``CocompletionInclusionAdjoint.catInfinityColimitInclusion_leftAdjoint_objIso,
  ``CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion,
  ``CocompletionInclusionAdjoint.exists_leftAdjoint_catInfinityColimitInclusion_eq,
  ``CocompletionInclusionAdjoint.presheaf_isUniversalUnit_catInfinityColimit,
  ``CocompletionInclusionAdjoint.finiteDiscreteShapes_le_smallShapes,
  ``CocompletionInclusionAdjoint.productPreservingPresheaf_isUniversalUnit_catInfinityColimit]
