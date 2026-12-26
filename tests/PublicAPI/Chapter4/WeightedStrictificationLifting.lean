import HigherToposTheory

open HigherToposTheory.OrdinaryCofibrantStrictification

example : List Lean.Name :=
  [``strictification_strict, ``strictification_exists_lift, ``strictification_exists_weak_lift,
   ``strictification_exists_weak_lift_of_graphFactorization, ``strictification_exists_weak_lift_of_fibrantCover,
   ``Result.exists_bifibrantSpan_of_weakReplacement,
   ``HigherToposTheory.OrdinaryStrictificationWeights.Resolution.projectiveCofibrations_initial_to_strict]
