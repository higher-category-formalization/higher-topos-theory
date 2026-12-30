module

import HigherToposTheory.Chapter6.PresentableDiagramOvercategories

open HigherToposTheory

-- HTT Proposition 5.5.3.10
example : List Lean.Name :=
  [``IsPresentableQuasicategory.simplicialOvercategory_of_small,
   ``isIndAccessible_and_admitsSmallColimits_simplicialOvercategory,
   ``exists_isColimitDiagram_simplicialOvercategory]
