module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``presentation, ``presentation_isGeometricEquivalence, ``bifibrantYoneda,
    ``projectivePresheafNerve, ``projectiveYonedaDiagram, ``projectiveYonedaStrictification,
    ``projectiveYonedaStrictification_isCategoricalEquivalence,
    ``projectiveYonedaDiagram_comp_strictification, ``realizationBifibrantYonedaIso,
    ``realizationBifibrantYoneda_naturality, ``realization_isQuillen_for_strictPresheafModel,
    ``projectiveYonedaOnUnderlyingCategory, ``realizationDerivedYonedaIso,
    ``areHomotopic_of_projectiveYoneda_comp, ``realizationDerivedAdjunctionOnNerves,
    ``projectiveYonedaCoefficientDiagram]
