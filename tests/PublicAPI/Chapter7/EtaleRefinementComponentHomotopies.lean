import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``schemeComponentHomotopy, ``schemeComponentMap_eq_of_componentMap_eq,
    ``connectedRefinementStages, ``strictToRefinementClass,
    ``schemeComponentsOnRefinementClasses, ``schemeComponentsOnRefinementClassesIso]
