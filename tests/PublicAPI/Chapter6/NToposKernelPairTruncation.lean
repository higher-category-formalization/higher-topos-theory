module

import HigherToposTheory

open HigherToposTheory

-- Kernel pairs of covers of truncated maps (HTT Lemma 5.5.6.15 in HTT Proposition 6.4.3.6)
example : List Lean.Name := [
  ``isTruncatedMorphism_sub_one_of_section,
  ``exists_isTruncatedMorphism_of_isPullbackObject,
  ``IsCechNerveOf.isPullbackObject_degree_one,
  ``IsCechNerveOf.exists_isTruncatedMorphism_degree_one,
  ``SiteSheaves.exists_isTruncatedMorphism_cechNerve_degree_one,
  ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_covers]
