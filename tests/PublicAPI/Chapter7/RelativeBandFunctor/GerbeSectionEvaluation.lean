module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name :=
  [``faithful_fixedBandForget, ``sectionShape, ``sectionShape_source, ``IsSectionEvaluation, ``circleSectionEvaluation,
   ``higherSectionEvaluation, ``circleUniformProductEvaluation, ``higherUniformProductEvaluation]
