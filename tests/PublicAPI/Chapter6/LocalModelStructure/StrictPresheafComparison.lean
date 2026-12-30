module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.StrictPresheafComparison`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.presheafObj,
  ``HigherToposTheory.LocalModelStructure.strictObj,
  ``HigherToposTheory.LocalModelStructure.presheafToStrict,
  ``HigherToposTheory.LocalModelStructure.strictToPresheaf,
  ``HigherToposTheory.LocalModelStructure.presheafToStrict_comp_strictToPresheaf,
  ``HigherToposTheory.LocalModelStructure.strictToPresheaf_comp_presheafToStrict,
  ``HigherToposTheory.LocalModelStructure.component_presheafToStrict_map,
  ``HigherToposTheory.LocalModelStructure.component_presheafToStrict_forget_map,
  ``HigherToposTheory.LocalModelStructure.presheafToStrictFull,
  ``HigherToposTheory.LocalModelStructure.strictToPresheafFull,
  ``HigherToposTheory.LocalModelStructure.presheafStrictNerveIso]
