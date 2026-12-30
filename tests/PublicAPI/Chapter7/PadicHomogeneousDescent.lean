module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicHomogeneousDescent
example : List Lean.Name :=
  [``WielandProfiniteSite.evalPadicResolution,
    ``WielandProfiniteSite.continuous_evalPadicResolution,
    ``WielandProfiniteSite.evalPadicResolution_injective,
    ``WielandProfiniteSite.evalPadicResolution_action,
    ``WielandProfiniteSite.evalHomogeneous_translate,
    ``WielandProfiniteSite.representationContinuousZpSet,
    ``WielandProfiniteSite.exists_finiteLevel_homogeneous]
