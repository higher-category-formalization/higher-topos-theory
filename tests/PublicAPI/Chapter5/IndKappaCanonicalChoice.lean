module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter5.IndKappaCanonicalChoice`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.IndKappaCanonicalChoice.accKappaToLargeCatSimplicial,
    ``HigherToposTheory.IndKappaCanonicalChoice.accKappaToLargeCat,
    ``HigherToposTheory.IndKappaCanonicalChoice.exists_categoricalEquivalence_of_accKappa_iso,
    ``HigherToposTheory.IndKappaCanonicalChoice.indKappaChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.trivialKanFibrations_indKappaChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.kanComplex_indKappaChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.isWeaklyContractible_indKappaChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.indKappaChoiceSpace_exists_functor_eq_iff,
    ``HigherToposTheory.IndKappaCanonicalChoice.indKappaChoiceSpace_isLocalizationFunctor,
    ``HigherToposTheory.IndKappaCanonicalChoice.areHomotopic_indKappa_choices,
    ``HigherToposTheory.IndKappaCanonicalChoice.nonempty_iso_indKappa_choices_obj,
    ``HigherToposTheory.IndKappaCanonicalChoice.exists_categoricalEquivalence_indKappa_choices_obj,
    ``HigherToposTheory.IndKappaCanonicalChoice.nonempty_iso_indKappa_choice_obj_indObjects,
    ``HigherToposTheory.IndKappaCanonicalChoice.exists_categoricalEquivalence_indKappa_choice_obj_indObjects,
    ``HigherToposTheory.IndKappaCanonicalChoice.indKappa_finiteColimits_canonicalRepresentative,
    ``HigherToposTheory.IndKappaCanonicalChoice.indKappaEssSmallChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.trivialKanFibrations_indKappaEssSmallChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.kanComplex_indKappaEssSmallChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.isWeaklyContractible_indKappaEssSmallChoiceSpace,
    ``HigherToposTheory.IndKappaCanonicalChoice.areHomotopic_indKappaEssSmall_choices,
    ``HigherToposTheory.IndKappaCanonicalChoice.nonempty_iso_indKappaEssSmall_choice_obj_indObjects,
    ``HigherToposTheory.IndKappaCanonicalChoice.exists_categoricalEquivalence_indKappaEssSmall_choice_obj_indObjects ]
