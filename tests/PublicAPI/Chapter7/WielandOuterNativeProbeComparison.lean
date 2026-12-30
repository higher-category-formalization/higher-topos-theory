import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite

example : List Lean.Name := [
  ``nativeOrbitDiagram, ``nativeOrbitRoundTripDiagram, ``nativeOrbitRoundTripDiagram_eq,
  ``nativeOrbitRoundTripDiagram_of_sheaf, ``nativeOrbitCounitHomotopy,
  ``nativeOrbitCounitHomotopy_cylinder, ``nativeOrbitCounitHomotopy_sheaf_cylinder, ``isIso_nativeOrbitCounitHomotopy_component, ``exists_orbitOuterNativeProbeComparison,
  ``nativeOuterDomainDiagram, ``nativeOuterDomainDiagram_edge, ``nativeFactorizationRestriction,
  ``exists_orbitOuterNativeDomainComparison, ``nonempty_iso_nativeOuterDomain_at_orbit,
  ``exists_orbitOuterCounitCone_nativeTransport,
  ``orbitOuterIdentityFactorization, ``orbitOuterIdentityProbe, ``nativeFactorizationRestriction_identity_edge,
  ``isIso_orbitOuterCounit_identity, ``orbitOuterNativeIdentityValueIso, ``orbitOuterNativeDomainComparison_identity,
  ``orbitOuterIdentityCommaVertex, ``exists_orbitOuterPointwiseLimit_counit_identity,
  ``orbitCoverTotalProjection, ``orbitCoverTotalCone, ``orbitCoverTotalCone_limit,
  ``exists_orbitOuterSheafDescentComparison]
