module

import HigherToposTheory

-- The fat undercategory preserves categorical fibrations and equivalences (before HTT 4.2.1.5)
example : List Lean.Name :=
  [ ``HigherToposTheory.hasLiftingProperty_fatUndercategoryPostcomp
  , ``HigherToposTheory.categoricalFibrations_fatUndercategoryPostcomp
  , ``HigherToposTheory.trivialKanFibrations_fatUndercategoryPostcomp
  , ``HigherToposTheory.isCategoricalFibration_fatUndercategoryPostcomp
  , ``HigherToposTheory.categoricalEquivalences_fatUndercategoryPostcomp
  , ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.fatUndercategoryPostcomp ]
