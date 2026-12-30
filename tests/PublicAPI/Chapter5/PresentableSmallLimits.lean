module

import HigherToposTheory

/-! Public import checks for small limits in presentable quasicategories (HTT 5.5.1.1, 5.5.2.4). -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.isPresentableQuasicategory_tfae,
   ``HigherToposTheory.IsPresentableQuasicategory.exists_limitDiagram,
   ``HigherToposTheory.IsPresentableQuasicategory.exists_final,
   ``HigherToposTheory.isQuasicategoryLeftAdjoint_of_areHomotopic_id]
