import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``IsConnectedAffineHypercover, ``exists_connectedAffine_refinement,
    ``isIso_splitComponentsToPresheaf_of_connectedAffine]
