module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``HypercoverIndex.ObjectClass.all,
  ``HypercoverIndex.ObjectClass.split,
  ``HypercoverIndex.Index,
  ``HypercoverIndex.isPullback_hom,
  ``HypercoverIndex.familyEquiv,
  ``HypercoverIndex.familyEquiv_precomp,
  ``HypercoverIndex.forgetAugmentation,
  ``HypercoverIndex.decode,
  ``HypercoverIndex.exists_bounded_refinement,
  ``HypercoverIndex.exists_bounded_extension,
  ``CoherentHypercoverIndex.KanIndex,
  ``CoherentHypercoverIndex.IndexNerve,
  ``CoherentHypercoverIndex.project_isPullback,
  ``CoherentHypercoverIndex.refinement_project,
  ``CoherentHypercoverIndex.completedVertex_project,
  ``CoherentHypercoverIndex.unit_geometricEquivalence,
  ``CoherentHypercoverIndex.exists_bounded_completed_extension,
  ``CoherentHypercoverIndex.exists_refined_nullhomotopy,
  ``HypercoverInitiality.ambient_op_filtered,
  ``HypercoverInitiality.SmallBoundedIndex,
  ``HypercoverInitiality.smallIndexIso,
  ``HypercoverInitiality.smallInclusion,
  ``HypercoverInitiality.smallBoundedIndex_op_filtered,
  ``HypercoverInitiality.coherent_small_initial,
  ``HypercoverInitiality.coherent_small_op_cofinal,
  ``HypercoverInitiality.inverse_limit_restrict_iff,
  ``HypercoverInitiality.mapping_colimit_restrict_iff]
