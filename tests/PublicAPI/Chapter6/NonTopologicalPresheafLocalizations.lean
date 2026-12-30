module

import HigherToposTheory

-- NonTopologicalPresheafLocalizations (HTT Remark 6.1.0.7)
example : List Lean.Name :=
  [ ``HigherToposTheory.exists_isAccessibleLeftExactLocalization_siteSheaves,
    ``HigherToposTheory.hypercompleteSiteSheafProperty,
    ``HigherToposTheory.isClosedUnderIsomorphisms_hypercompleteSiteSheafProperty,
    ``HigherToposTheory.hypercompleteSiteSheafProperty_le,
    ``HigherToposTheory.restrictObjectProperty_hypercompleteSiteSheafProperty,
    ``HigherToposTheory.exists_isAccessibleLeftExactLocalization_hypercompleteSiteSheaves,
    ``HigherToposTheory.isInfinityTopos_hypercompleteSiteSheaves,
    ``HigherToposTheory.isTopologicalReflectiveSubcategory_hypercompleteSiteSheafProperty_iff,
    ``HigherToposTheory.exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff,
    ``HigherToposTheory.eq_of_siteSheafProperty_eq_hypercompleteSiteSheafProperty,
    ``HigherToposTheory.forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty,
    ``HigherToposTheory.hypercompletion_siteSheaves_openGrothendieckTopology_eq_top_iff,
    ``HigherToposTheory.forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space,
    ``HigherToposTheory.forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_sequences,
    ``HigherToposTheory.exists_accessibleLeftExactLocalization_presheaves_forall_siteSheafProperty_ne ]
