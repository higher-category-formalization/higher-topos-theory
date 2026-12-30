module

import HigherToposTheory

open HigherToposTheory.RelativeBandFunctor

example : List Lean.Name := [
  ``exists_bandedGerbeSelfPullbackSection,
  ``exists_gerbeBanding_of_fixedMark,
  ``nonempty_bandedGerbeIso_of_sectionEvaluation,
  ``HasPointedBandPresentation,
  ``exists_markedTrivialProduct_of_section,
  ``exists_localGerbeSplitting
]
