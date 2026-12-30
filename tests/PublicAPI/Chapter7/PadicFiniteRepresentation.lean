module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicFiniteRepresentation
example : List Lean.Name :=
  [``WielandProfiniteSite.padicReductionHom,
    ``WielandProfiniteSite.padicReductionHom_ofAdd,
    ``WielandProfiniteSite.padicReductionHom_surjective,
    ``WielandProfiniteSite.kernelFixedSubmodule,
    ``WielandProfiniteSite.mem_kernelFixedSubmodule_iff,
    ``WielandProfiniteSite.kernelFixedSubmodule_invariant,
    ``WielandProfiniteSite.kernelFixedRepresentation,
    ``WielandProfiniteSite.kernelFixedRepresentation_kernel,
    ``WielandProfiniteSite.padicReductionEquiv,
    ``WielandProfiniteSite.finiteQuotientRepresentation,
    ``WielandProfiniteSite.finiteQuotientRepresentation_apply,
    ``WielandProfiniteSite.finiteQuotientTopRep,
    ``WielandProfiniteSite.finiteQuotientInclusion,
    ``WielandProfiniteSite.finiteQuotientInclusion_apply,
    ``WielandProfiniteSite.exists_finiteRepresentation_factor]
