module

import HigherToposTheory

open HigherToposTheory

-- Colimit descent gives disjoint coproducts (HTT 6.1.3.19)
example : List Lean.Name :=
  [``HigherToposTheory.HasColimitDescent.hasDisjointCoproducts,
    ``HigherToposTheory.GiraudDisjointness.isPushoutSquare_snd_comp,
    ``HigherToposTheory.GiraudDisjointness.isPullbackSquare_snd_comp]
