import HigherToposTheory

open HigherToposTheory.OrdinaryCofibrantStrictification

example : List Lean.Name :=
  [``strictification_strict, ``strictification_exists_lift,
   ``HigherToposTheory.OrdinaryStrictificationWeights.Resolution.projectiveCofibrations_initial_to_strict]
