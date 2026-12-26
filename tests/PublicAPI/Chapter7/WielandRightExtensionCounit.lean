module

import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite.SieveComponents

example : List Lean.Name :=
  [``orbitRightKanIdentity, ``orbitRightKanIdentityIsInitial, ``orbitRightKanIdentityVertex,
    ``isInitial_orbitRightKanIdentityVertex, ``orbitRightKanIdentityVertex_proj,
    ``orbitRightExtensionCounit, ``isIso_orbitRightExtensionCounit,
    ``orbitRightExtensionCounit_bijective, ``orbitRightExtensionCounit_naturality,
    ``isFullyFaithful_orbitRightExtension,
    ``orbitSheafRightExtension, ``orbitSheafRightExtension_ι, ``orbitSheafRoundTrip,
    ``orbitSheafRoundTrip_ι, ``orbitSheafRoundTrip_eq_restrict,
    ``isFullyFaithful_orbitSheafRightExtension, ``exists_orbitSheafRightExtensionCounit]
