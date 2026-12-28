module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.GeometricPointEtale

example : List Lean.Name := [
  ``smallAffineEtaleSheafEquiv,
  ``stalkRestrictionIso,
  ``exists_etaleSheavesEquiv,
  ``exists_etaleHypercompletionEquiv,
  ``exists_namedSectionsTransport,
  ``exists_etaleShapeComparison,
  ``pointCechZero_schemeRefinement,
  ``completedCoverLabels_moving,
  ``exists_boundedTwoCopyRefinement]
