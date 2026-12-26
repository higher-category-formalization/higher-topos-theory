import HigherToposTheory

open HigherToposTheory.WielandProfiniteSite.SieveComponents

example : List Lean.Name := [
  ``branchElementsEquiv,
  ``eligible,
  ``restrictedOver,
  ``restrictedOverProj,
  ``elementsToOverOp,
  ``overOpToElements,
  ``elementsOverOpIso,
  ``branchOverOpIso,
  ``branchOverOpIso_comp_proj,
  ``branchOverOp_nerve]
