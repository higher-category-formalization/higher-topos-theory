module

public import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.RealVarietyHeytingSpectrum`
-/

public section

example : List Lean.Name :=
  [ ``HigherToposTheory.RealVarietyHeytingSpectrum.RealVariety
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.isSemialgebraic_realVariety
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.isClosed_realVariety
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.OpenSemialgebraic
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.isHeytingSpace_heytingSpectrum_openSemialgebraic
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.hasHeytingDimLE_heytingSpectrum_of_oRank
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.oRank_realVariety_le_ringKrullDim
  , ``HigherToposTheory.RealVarietyHeytingSpectrum.hasHeytingDimLE_heytingSpectrum_openSemialgebraic
  ]
