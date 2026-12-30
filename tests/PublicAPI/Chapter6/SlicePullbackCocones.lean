module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.SlicePullbackCocones`
(pullbacks of colimit cocones along an arrow, and pullbacks of monomorphisms along themselves).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``SlicePullback.isIso_apex_of_isColimitDiagram,
  ``SlicePullback.isIso_overVertexEdgeStruct_functor_of_isMonomorphism]
