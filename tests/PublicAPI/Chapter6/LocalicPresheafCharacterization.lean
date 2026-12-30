module

import HigherToposTheory

-- LocalicPresheafCharacterization (HTT Proposition 6.4.5.9)
example : List Lean.Name :=
  [``HigherToposTheory.categoricalEquivalences_truncatedObjectsMap,
    ``HigherToposTheory.exists_categoricalEquivalences_of_isLocalic,
    ``HigherToposTheory.truncatedObjectsUliftIso,
    ``HigherToposTheory.exists_ambientLift_isInfinityTopos,
    ``HigherToposTheory.isTopologicalLocalization_ambientLift_presheaves,
    ``HigherToposTheory.isTopologicalLocalization_comp_categoricalEquivalences,
    ``HigherToposTheory.localicPresheafCharacterization,
    ``HigherToposTheory.localicSiteCharacterization,
    ``HigherToposTheory.IsLocalic.of_categoricalEquivalences,
    ``HigherToposTheory.localicStableUnderTopologicalLocalization,
    ``HigherToposTheory.isInfinityTopos_of_isTopologicalLocalization,
    ``HigherToposTheory.IsENatLocalic,
    ``HigherToposTheory.IsENatLocalic.isInfinityTopos,
    ``HigherToposTheory.isENatLocalic_of_isTopologicalLocalization]
