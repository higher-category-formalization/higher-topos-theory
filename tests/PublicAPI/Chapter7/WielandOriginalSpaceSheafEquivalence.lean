module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite.SieveComponents

example : List Lean.Name :=
  [``finiteSheafOrbitRestriction,
    ``finiteSheafOrbitRestriction_ι, ``chosenOrbitSheafRightExtension,
    ``chosenOrbitSheafRightExtension_ι, ``exists_finiteSheafRestrictionUnit,
    ``exists_chosenOrbitSheafRightExtensionCounit, ``categoricalEquivalences_finiteSheafOrbitRestriction,
    ``isLocalic_wielandInfinitySheaves]
