module

import HigherToposTheory

open HigherToposTheory.HoyoisFullDHI

example : List Lean.Name :=
  [``exists_boundedDerivedLocalizationCospan, ``exists_fixedFullSplitGlobalSectionsComparison,
    ``FixedFullSplitGlobalSectionsComparison, ``FixedGlobalSectionsSiteData,
    ``fixedGlobalSectionsSiteData, ``exists_fixedFullSplitGlobalSectionsComparison_of_site]
