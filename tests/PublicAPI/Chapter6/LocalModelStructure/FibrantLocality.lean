module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.FibrantLocality`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.isModelCompatible_injective,
  ``HigherToposTheory.LocalModelStructure.isModelCompatible_local,
  ``HigherToposTheory.LocalModelStructure.isFibrant_local_iff_mapping,
  ``HigherToposTheory.LocalModelStructure.simplexPresheafMap,
  ``HigherToposTheory.LocalModelStructure.NerveMappingComparison,
  ``HigherToposTheory.LocalModelStructure.isFibrant_local_iff_isLocal,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_of_mapping]
