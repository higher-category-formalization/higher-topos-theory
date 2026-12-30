module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``exists_ambientBifibrantCoefficients_of_combinatorial,
    ``hasPresheafLocalization_ambientBifibrantNerve,
    ``exists_commonAmbientBifibrantCoefficients_of_reflector,
    ``exists_commonAmbientBifibrantCoefficients]
