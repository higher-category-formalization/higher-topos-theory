module

import HigherToposTheory.Chapter6.AccessibleInvertedObjects

open HigherToposTheory

example : List Lean.Name :=
  [``exists_colimitDiagram_nerve_of_directed_subcomplexes,
   ``isKappaAccessibleQuasicategory_fullSubcategory_of_filteredColimits,
   ``exists_filteredColimit_of_equivalenceTests,
   ``exists_isKappaAccessibleQuasicategory_fullSubcategory_of_isEquivalenceEdge,
   ``isIndAccessible_fullSubcategory_and_isAccessibleFunctor_ι_of_isEquivalenceEdge,
   ``isPresentableQuasicategory_fullSubcategory_of_isEquivalenceEdge]
