module

import HigherToposTheory.Chapter5.PresentableUndercategories

open HigherToposTheory

-- HTT Proposition 5.5.3.11
example : List Lean.Name :=
  [``admitsSmallColimits_simplicialUndercategory_of_diagram,
   ``IsPresentableQuasicategory.simplicialUndercategory,
   ``isIndAccessible_and_admitsSmallColimits_simplicialUndercategory,
   ``IsPresentableQuasicategory.fatUndercategory]
