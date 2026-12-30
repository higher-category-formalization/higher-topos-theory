module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

example : List Lean.Name :=
  [``nonempty_simplicialNerve_compStruct, ``homMk_nerveEdgeOfHom_eq,
    ``exists_edge_simplicialNerve, ``simplicialNerveHomotopyLift_map_bijective,
    ``homotopyCategoryULiftEquivalence, ``CollageComparison.homEquiv_leftTrans,
    ``CollageComparison.adjunction_eq_of_homEquiv_eq,
    ``IsQuasicategoryLeftAdjoint.isUnit_of_bijective_component_comp,
    ``IntervalCorrespondence.homotopyAdjunction_homEquiv_eq_iff,
    ``IntervalCorrespondence.eq_homotopyAdjunction,
    ``IntervalCorrespondence.exists_isUnit_homotopyAdjunction,
    ``IntervalCorrespondence.exists_homotopyCategory_comparison,
    ``SimplicialTensorCotensor.simplicialHomVertex_mappingVertexEquiv,
    ``nerveToLocalization_map_bijective, ``bifibrantNerveToLocalization,
    ``nerveToLocalization_map_homMk,
    ``nerveMapLocalizationIso, ``collageToLocalization_bijective,
    ``sourceBlockIso_hom_app, ``targetBlockIso_hom_app, ``leftCylinderHom, ``rightCylinderHom,
    ``SplitUniverseQuillen.ObjectPresentation.exists_isUnit_homotopyAdjunction,
    ``exists_derivedFunctor_comparison, ``nonempty_leftDerivedIso, ``nonempty_rightDerivedIso,
    ``exists_derivedFunctor_comparison_onNerves]
