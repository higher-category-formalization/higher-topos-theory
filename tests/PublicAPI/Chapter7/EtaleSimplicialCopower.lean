import HigherToposTheory

open HigherToposTheory.SimplicialCopower HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``copower, ``atVertex, ``comparison, ``atVertex_comparison,
    ``realizeCopowerIso, ``componentsCopowerIso]
