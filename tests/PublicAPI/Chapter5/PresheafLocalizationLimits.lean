module

import HigherToposTheory

/-! Public import checks for small limits in presheaves and in their reflective localizations. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.PresheafAmbient.exists_limitDiagram,
   ``HigherToposTheory.PresheafAmbient.AdmitsSmallColimits.ulift,
   ``HigherToposTheory.HasPresheafLocalization,
   ``HigherToposTheory.HasPresheafLocalization.exists_limitDiagram,
   ``HigherToposTheory.HasPresheafLocalization.exists_limitDiagram_empty,
   ``HigherToposTheory.HasPresheafLocalization.exists_final,
   ``HigherToposTheory.isFinal_apex_of_empty_limit]
