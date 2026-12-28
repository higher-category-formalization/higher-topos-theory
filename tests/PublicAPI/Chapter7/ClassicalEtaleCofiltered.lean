import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``exists_original_strict_equalizer, ``originalIndex_isCofiltered,
    ``classicalIndex_isCofiltered, ``exists_actual_strict_equalizer]
