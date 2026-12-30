module

import HigherToposTheory

open HigherToposTheory.MonotoneCollage in
example : List Lean.Name := [
  ``targetNerve,
  ``collapseNerve,
  ``collapsePrecompositionUnit,
  ``collapsePrecompositionUnit_isUnit,
  ``collapsePrecompositionUnit_evalSource]
