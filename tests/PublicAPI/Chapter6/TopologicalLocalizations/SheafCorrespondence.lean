module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- Topologies and topological strongly saturated classes (HTT Proposition 6.2.2.17)
example : List Lean.Name := [
  ``sheafClass,
  ``topologyOfClass_sheafClass,
  ``topologyEquivTopologicalClassesOfIsLeftExact]
