module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- The sieve-limit comparison diagram of HTT Remark 6.2.2.15
example : List Lean.Name := [
  ``sieveConeToOver,
  ``sieveConeToOver_diagram,
  ``sieveConeToOver_point,
  ``sieveConeToOver_projection,
  ``projection_overcategoryVertex_id,
  ``overSieveValueCone,
  ``overSieveValueCone_diagram,
  ``overSieveValueCone_point,
  ``overSieveValueCone_restrict,
  ``overSieveDiagramFamily,
  ``overSieveValueConeUniversal,
  ``overSieveValueConeUniversal_diagram,
  ``overSieveValueConeUniversal_point,
  ``overSieveValueConeUniversal_eval,
  ``overSieveLimitCone,
  ``overSieveLimitCone_diagram,
  ``isLimitDiagram_overSieveLimitCone,
  ``overSieveLimitFunctor,
  ``overSieveLimitCone_point,
  ``isLimitDiagram_overSieveLimitCone_eval,
  ``isSieveLimit_overSieveLimitFunctor_restrict,
  ``overSieveLimitComparisonFunctionEdge,
  ``overSieveLimitComparisonHomotopy,
  ``overSieveLimitComparisonAt,
  ``isIso_overSieveLimitComparisonAt_iff,
  ``overSieveLimitComparisonAt_naturality,
  ``sieveLimitDiagram_leftSquare,
  ``sieveLimitDiagram_rightSquare,
  ``sieveLimitDiagram_topComposite,
  ``sieveLimitDiagram_topComposite_eq_eval,
  ``sieveLimitDiagram_bottomComposite,
  ``sieveLimitDiagram_outerRectangle
]
