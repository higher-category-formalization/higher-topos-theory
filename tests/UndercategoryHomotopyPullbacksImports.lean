module

import HigherToposTheory.Chapter5.UndercategoryHomotopyPullbacks

/-! The narrow module exposes the strict and Joyal pullback comparisons and their projections. -/

example : List Lean.Name :=
  [ ``HigherToposTheory.joyalPullbackGap_fst
  , ``HigherToposTheory.joyalPullbackGap_snd
  , ``HigherToposTheory.isJoyalHomotopyCartesian_iff_of_fibrantCospan
  , ``HigherToposTheory.simplicialUndercategoryPostcompTo_projection
  , ``HigherToposTheory.simplicialUndercategoryPostcompTo_isPullback
  , ``HigherToposTheory.isJoyalHomotopyCartesian_simplicialUndercategory
  ]
