module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite.SieveComponents

example : List Lean.Name :=
  [``orbitCommaChart, ``orbitCommaChart_obj, ``liftedOrbitCommaChart,
    ``isLeftCofinal_liftedOrbitCommaChart,
    ``isLimitDiagram_iff_orbitCommaChart, ``orbitRestrictionChart, ``isLeftCofinal_orbitRestrictionChart,
    ``nativeOrbitRestrictionCone, ``nativeOrbitRestrictionCone_chart, ``isLimitDiagram_nativeOrbitRestrictionCone,
    ``orbitRightExtension, ``orbitRightExtension_pointwise, ``orbitRightExtensionUnit,
    ``orbitRightExtensionHoAdjunction, ``isIso_orbitRightExtensionUnit,
    ``isIso_evaluation_orbitRightExtensionUnit, ``finiteSheafOrbitRightExtensionUnit,
    ``isIso_finiteSheafOrbitRightExtensionUnit, ``orbitProbeRestriction, ``orbitRightExtensionProjection,
    ``orbitRightExtensionUnit_projection, ``orbitRightExtensionUnit_eval_comp_projection]
