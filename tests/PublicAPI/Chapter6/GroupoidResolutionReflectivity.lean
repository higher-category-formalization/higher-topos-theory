module

import HigherToposTheory

open HigherToposTheory.GroupoidResolutionReflectivity

example : List Lean.Name :=
  [ ``isIso_precomposition_iff_isIso_nativePrecomposition,
    ``simplicialObjectVertexEquiv_functionSpaceVertexEquiv,
    ``groupoidObjectProperty_mk_iff,
    ``isLocalizationMorphism_groupoidObjectProperty_iff,
    ``GeneratesGroupoidResolutions,
    ``HasGroupoidLocalizations,
    ``isReflectiveSubcategory_groupoidObjectProperty_iff,
    ``generatesGroupoidResolutions_iff_hasGroupoidLocalizations,
    ``generatesGroupoidResolutions_iff_isReflectiveSubcategory,
    ``exists_exhibitsGroupoidResolution_of_isReflectiveSubcategory,
    ``isReflectiveSubcategory_groupoidObjectProperty_of_effective,
    ``bijective_homMk_comp_of_isIso_precomposition,
    ``exists_iso_of_exhibitsGroupoidResolution,
    ``areHomotopic_target_of_exhibitsGroupoidResolution,
    ``exists_exhibitsGroupoidResolution_with_lemmas ]
