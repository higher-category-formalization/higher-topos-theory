module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``isEssentiallySmallSpace_relativeDiagramCoreFiber,
  ``isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified,
  ``isEssentiallySmallQuasicategory_comp_strictFiber_of_rightFibration,
  ``isEssentiallySmallSpace_strictFiber_of_pointedClassifiedRightFibration,
  ``isEssentiallySmallSpace_pointedRelativeDiagramCoreDegreeFiber
]
