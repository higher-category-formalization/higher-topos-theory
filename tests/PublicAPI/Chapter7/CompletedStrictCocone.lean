import HigherToposTheory

open HigherToposTheory.HoyoisTestSpaceNaturality

example : List Lean.Name :=
  [``completedStrictCocone, ``completedStrictCocone_naturality,
    ``isColimitDiagram_completedStrictCocone]
