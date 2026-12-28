module

import HigherToposTheory

open HigherToposTheory.StrictHypercoverMapping HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``namedGlobalSections, ``namedGlobalSections_inverseImage, ``namedShapeFunctor_eq_testPresheaf,
    ``boundedPresheafProjectionOp, ``smallIntrinsicSource, ``smallIntrinsicLocalized,
    ``smallIntrinsicCoefficientCylinder, ``smallIntrinsicCoefficientCylinder_source,
    ``smallIntrinsicCoefficientCylinder_target]
