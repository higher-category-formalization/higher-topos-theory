module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.LocallySurjectiveConverse`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.SiteSheaves.isLocallySurjective_of_isEffectiveEpimorphism,
  ``HigherToposTheory.SiteSheaves.isEffectiveEpimorphism_iff_isLocallySurjective,
  ``HigherToposTheory.LocalModelStructure.HasLocalZeroLifts,
  ``HigherToposTheory.LocalModelStructure.hasLocalZeroLifts_iff_strictLiftSieve_zero,
  ``HigherToposTheory.LocalModelStructure.hasLocalZeroLifts_iff_isLocallySurjective]
