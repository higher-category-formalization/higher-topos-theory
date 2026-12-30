module

import HigherToposTheory

-- NerveCocartesianFibrations (the coCartesian dual of HTT Remark 2.4.2.2)
example : List Lean.Name :=
  [``HigherToposTheory.isHomLift_op_iff,
   ``HigherToposTheory.isStronglyCartesian_op_iff,
   ``HigherToposTheory.isCocartesianEdge_nerveMap_iff_isStronglyCocartesian,
   ``HigherToposTheory.isCocartesianEdge_nerveMap_iff_isStronglyCocartesian_hom,
   ``HigherToposTheory.isCocartesianFibration_nerveMap_iff_isFibered_op,
   ``HigherToposTheory.isFibered_op_iff,
   ``HigherToposTheory.isCocartesianFibration_nerveMap_iff]
