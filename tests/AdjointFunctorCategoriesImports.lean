import HigherToposTheory

open HigherToposTheory.AdjointFunctorCategories

example : List Lean.Name :=
  [``FunLeft, ``FunRight, ``Paired, ``lift_adjoint_pair,
    ``existsRightMateSquares, ``TwistedAttachment.endpointFibrations,
    ``TwistedAttachment.relativeComparison, ``trivialKanFibrations_adjointComparisonSections,
    ``exists_adjointFunctorEquivalence]
