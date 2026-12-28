import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite

example : List Lean.Name :=
  [``isClopen_connectedComponent_of_noetherian, ``connectedAffine, ``exists_connectedAffine_chart,
    ``exists_connectedAffine_site_chart, ``exists_connectedAffine_cover]
