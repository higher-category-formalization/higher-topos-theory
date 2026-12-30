import HigherToposTheory

open HigherToposTheory.OriginalOrdinaryStrictification

example : List Lean.Name :=
  [``coherentOf, ``cofibrantStrictification, ``exists_strict_of_compatibleReplacement,
   ``exists_strict_of_functorialFibrantReplacement, ``exists_strict_of_functorialFactorization,
   ``homotopic_of_bifibrantReplacement, ``homotopic_of_bifibrantCover,
   ``homotopic_of_bifibrantCover_of_weakFibrantReplacement]
