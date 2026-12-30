module

import HigherToposTheory

-- The umbrella alone exports both the simultaneous-witness and actual-orbit APIs.
example : List Lean.Name := [
  ``HigherToposTheory.CompactOrbitTests.eventually_fixed,
  ``HigherToposTheory.CompactOrbitTests.fixedCoconeIsColimit,
  ``HigherToposTheory.CompactOrbitTests.continuous_colimOrbit,
  ``HigherToposTheory.CompactOrbitTests.comparison_at_stage,
  ``HigherToposTheory.CompactOrbitTests.isIso_fixedComparison,
  ``HigherToposTheory.CompactOrbitTests.orbitRepresentable,
  ``HigherToposTheory.CompactOrbitTests.orbitComparison_at_stage,
  ``HigherToposTheory.CompactOrbitTests.isIso_orbitComparison,
  ``HigherToposTheory.CompactOrbitTests.continuous_orbitFunctor,
  ``HigherToposTheory.CompactOrbitTests.isIso_openOrbitComparison]
