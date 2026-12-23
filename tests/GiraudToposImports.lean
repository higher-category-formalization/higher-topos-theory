module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name :=
  [``GiraudPresheafPresentation.exists_finiteSiteReflection_withCompactModel_above,
    ``GiraudPresheafPresentation.exists_finiteSiteLocalization_withCompactModel_above,
    ``GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization,
    ``isInfinityTopos_of_giraud]
