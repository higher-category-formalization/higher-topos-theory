module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 6.4.3.6: `X ≃ Shv≤n−1(C)` under hypotheses (i)–(iv)
example : List Lean.Name := [
  ``SiteSheaves.isTruncatedObject_sheavesOnSite_iff,
  ``SiteSheaves.printedYonedaVertex_mem_sheavesOnSite,
  ``SiteSheaves.exists_canonicalSetting_of_hasDisjointCoproducts,
  ``SiteSheaves.exists_categoricalEquivalences_truncatedSheaves_canonicalTopology,
  ``SiteSheaves.exists_categoricalEquivalences_truncatedSheaves]
