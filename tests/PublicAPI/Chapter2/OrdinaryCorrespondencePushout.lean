module

import HigherToposTheory

-- OrdinaryCorrespondencePushout (HTT §2.3.1 p. 98, Hub #5269)
example : List Lean.Name :=
  [``HigherToposTheory.OrdinaryCorrespondence.collageInl,
   ``HigherToposTheory.OrdinaryCorrespondence.collageInr,
   ``HigherToposTheory.OrdinaryCorrespondence.collageMixed,
   ``HigherToposTheory.OrdinaryCorrespondence.collageInl_map_comp_collageMixed,
   ``HigherToposTheory.OrdinaryCorrespondence.collageMixed_comp_collageInr_map,
   ``HigherToposTheory.OrdinaryCorrespondence.CompositeCollage,
   ``HigherToposTheory.OrdinaryCorrespondence.compApp_id,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutLeft,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutRight,
   ``HigherToposTheory.OrdinaryCorrespondence.pushout_condition,
   ``HigherToposTheory.OrdinaryCorrespondence.pushout_obj_eq,
   ``HigherToposTheory.OrdinaryCorrespondence.pushout_map_eq,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutDescMixed,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutDescMixed_compMk,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutDescObj,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutDescMap,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutDesc,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutLeft_comp_pushoutDesc,
   ``HigherToposTheory.OrdinaryCorrespondence.pushoutRight_comp_pushoutDesc,
   ``HigherToposTheory.OrdinaryCorrespondence.pushout_hom_ext,
   ``HigherToposTheory.OrdinaryCorrespondence.existsUnique_pushoutDesc,
   ``HigherToposTheory.OrdinaryCorrespondence.outerInclusion,
   ``HigherToposTheory.OrdinaryCorrespondence.outerInclusionFullyFaithful,
   ``HigherToposTheory.OrdinaryCorrespondence.outerProp,
   ``HigherToposTheory.OrdinaryCorrespondence.outerProp_outerInclusion,
   ``HigherToposTheory.OrdinaryCorrespondence.outerLift,
   ``HigherToposTheory.OrdinaryCorrespondence.outerEquivalence,
   ``HigherToposTheory.OrdinaryCorrespondence.compositeOuterEquivalence]
