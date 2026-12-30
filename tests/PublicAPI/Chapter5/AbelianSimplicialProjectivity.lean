module

import HigherToposTheory

open HigherToposTheory

-- Classical projectivity via Set-valued simplicial colimits in an arbitrary abelian category
-- (HTT Example 5.5.8.21, first assertion)
example : List Lean.Name := [
  ``AbelianSimplicialProjectivity.cechCocone,
  ``AbelianSimplicialProjectivity.isColimitCechCocone,
  ``AbelianSimplicialProjectivity.exists_lift_of_preservesColimit_cechNerve,
  ``AbelianSimplicialProjectivity.projective_of_preservesSimplicialColimits,
  ``AbelianSimplicialProjectivity.preservesSimplicialColimits_of_preservesFiniteColimits,
  ``AbelianSimplicialProjectivity.isColimitCoforkOfSurjectivePairs,
  ``AbelianSimplicialProjectivity.exists_reflexivePair_lift_of_projective,
  ``AbelianSimplicialProjectivity.preservesSimplicialColimits_of_projective,
  ``AbelianSimplicialProjectivity.projective_iff_preservesSimplicialColimits,
  ``AbelianSimplicialProjectivity.preservesFiniteColimits_preadditiveCoyonedaObj_iff_preservesSimplicialColimits,
  ``AbelianSimplicialProjectivity.preservesHomology_preadditiveCoyoneda_iff_preservesSimplicialColimits,
  ``AbelianSimplicialProjectivity.exact_preadditiveCoyoneda_iff_preservesSimplicialColimits,
  ``AbelianSimplicialProjectivity.projective_addCommGrpCat_ulift_int,
  ``AbelianSimplicialProjectivity.preservesSimplicialColimits_forget_addCommGrpCat,
  ``AbelianSimplicialProjectivity.preservesSimplicialColimits_comp_forget_addCommGrpCat]
