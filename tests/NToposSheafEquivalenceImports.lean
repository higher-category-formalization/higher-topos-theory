module

import HigherToposTheory.Chapter6.NToposSheafEquivalence

/-! The module `HigherToposTheory.Chapter6.NToposSheafEquivalence` alone exposes its results,
together with the canonical-setting and coproduct API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``SiteSheaves.isTruncatedObject_sheavesOnSite_iff,
    ``SiteSheaves.printedYonedaVertex_mem_sheavesOnSite,
    ``SiteSheaves.exists_canonicalSetting_of_hasDisjointCoproducts,
    ``SiteSheaves.exists_categoricalEquivalences_truncatedSheaves_canonicalTopology,
    ``SiteSheaves.exists_categoricalEquivalences_truncatedSheaves,
    ``SiteSheaves.exists_canonicalSetting_of_isPresentable_of_isTruncatedObject,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts,
    ``DisjointCoproductPullback.HasDisjointCoproducts, ``IsNCategory, ``truncatedObjects]
