module

import HigherToposTheory

open HigherToposTheory.AllShapes

example : List Lean.Name := [
  ``ReachabilityPoset,
  ``reachabilityClass,
  ``reachabilityClass_le_iff,
  ``reachabilityClass_surjective,
  ``lowerSetCompletion,
  ``lowerSetUnit,
  ``lowerSetUnit_vertex,
  ``lowerSetCompletion_admits,
  ``isIso_lowerSetRestriction,
  ``categoricalEquivalences_lowerSetRestriction,
  ``isFreeCocompletion_lowerSetUnit,
  ``lowerSetObject,
  ``lowerSetUnit_isUniversal,
  ``exists_leftAdjoint_allShapesInclusion,
  ``leftAdjoint_allShapes_objIso]
