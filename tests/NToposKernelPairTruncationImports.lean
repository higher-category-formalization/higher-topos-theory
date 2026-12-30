module

import HigherToposTheory.Chapter6.NToposKernelPairTruncation

/-! The module `HigherToposTheory.Chapter6.NToposKernelPairTruncation` alone exposes its results,
together with the pullback-object and Čech-induction API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``isTruncatedMorphism_sub_one_of_section,
    ``exists_isTruncatedMorphism_of_isPullbackObject,
    ``IsCechNerveOf.isPullbackObject_degree_one,
    ``IsCechNerveOf.exists_isTruncatedMorphism_degree_one,
    ``SiteSheaves.exists_isTruncatedMorphism_cechNerve_degree_one,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_covers,
    ``IsPullbackObject, ``SiteSheaves.essentialImageProperty_of_isTruncatedObject]
