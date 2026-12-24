module

import HigherToposTheory

open HigherToposTheory

-- TopologicalLocalizations (HTT 6.2.1.6)
example : List Lean.Name :=
  [``HigherToposTheory.isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessible_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessible_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isAccessibleOfSize_and_isLeftExact_of_isTopologicalLocalization,
    ``HigherToposTheory.isLocal_invertedArrows_iff_isIso_unit,
    ``HigherToposTheory.isLocal_invertedArrows_iff_mem_essImage,
    ``HigherToposTheory.isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated,
    ``HigherToposTheory.exists_isKappaCompactObject_of_isKappaAccessibleQuasicategory,
    ``HigherToposTheory.exists_forall_isKappaCompactObject_of_small]

-- Topological localizations and sheaves on a site (HTT §6.2.2)
example : List Lean.Name :=
  [``IsTopologicalReflectiveSubcategory,
    ``representableSubobjectClassesEquivSieve,
    ``monoOfSieve,
    ``coveringMonos,
    ``IsSiteSheaf,
    ``siteSheaves,
    ``siteSheaves_eq_sheavesOnSite,
    ``topologyOfClass,
    ``stronglySaturatedClosure_coveringMonos_topologyOfClass,
    ``mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff,
    ``mem_invertedArrows_iff_mem_sieves,
    ``eq_of_isSiteSheaf_iff,
    ``isLocalEquivalence_coveringMonos_iff_mem_stronglySaturatedClosure,
    ``isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves,
    ``isLeftExact_plus]
