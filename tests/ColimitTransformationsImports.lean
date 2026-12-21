module

import HigherToposTheory

/-! The colimit-transformation lemmas used for HTT Proposition 6.2.3.4 are available through the
Book root. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isIso_apex_of_isColimitDiagram,
    ``exists_isCartesianTransformation_of_apex,
    ``exists_isCartesianTransformation_isColimitDiagram]
