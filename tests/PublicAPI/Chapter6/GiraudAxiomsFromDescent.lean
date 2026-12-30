module

import HigherToposTheory

open HigherToposTheory

-- Colimit descent: universal colimits and effective groupoids (HTT 6.1.3.19)
example : List Lean.Name :=
  [``HigherToposTheory.HasColimitDescent,
    ``HigherToposTheory.HasColimitDescent.hasSmallUniversalColimits,
    ``HigherToposTheory.HasColimitDescent.isEffectiveGroupoid,
    ``HigherToposTheory.IsGeometricRealization.isCechNerve_of_hasColimitDescent]
