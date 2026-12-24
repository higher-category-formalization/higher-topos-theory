module

import HigherToposTheory.Chapter6.SimplicialObjectDegrees

/-!
Import regression test for `HigherToposTheory.Chapter6.SimplicialObjectDegrees`: the public
declarations resolve through the module.
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.SimplicialObjectIn.degree_comp
  , ``HigherToposTheory.SimplicialObjectIn.degree_const
  ]
