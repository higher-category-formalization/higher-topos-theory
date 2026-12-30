module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- CocartesianClassifyingFunctors (HTT Definition 3.3.2.2)
example : List Lean.Name :=
  [``HigherToposTheory.realizationOpIso_comp,
    ``HigherToposTheory.catInfinityUnit_singularOpposite_twice,
    ``HigherToposTheory.catInfinityOpposite_comp_catInfinityOpposite,
    ``HigherToposTheory.ClassifiesCartesianFibration.of_isPullback,
    ``HigherToposTheory.ClassifiesCocartesianFibration.of_isPullback,
    ``HigherToposTheory.ClassifiesCocartesianFibration.exists_fiber_equivalence,
    ``HigherToposTheory.areHomotopic_const_catInfinity,
    ``HigherToposTheory.areHomotopic_const_comp_catInfinityOpposite,
    ``HigherToposTheory.classifiesCocartesianFibration_comp_catInfinityOpposite_iff,
    ``HigherToposTheory.pointClassifier,
    ``HigherToposTheory.classifiesCocartesianFibration_point_iff,
    ``HigherToposTheory.classifiesCartesianFibration_op_point_iff,
    ``HigherToposTheory.IsCartesianClassifiedBy.classifiesLargeCartesianFibration,
    ``RelativeNerve.areHomotopic_strictQuasicategoryDiagramNerve_comp_catInfinityOpposite,
    ``RelativeNerve.classifiesCocartesianFibration_relativeNerveProjection]
