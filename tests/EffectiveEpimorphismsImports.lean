module

import HigherToposTheory

/-! A public caller can build an effective epimorphism from the exposed definitions, and the
names of the new API resolve through the root import. -/

open CategoryTheory Opposite HigherToposTheory
open scoped Simplicial

universe u

variable {C : SSet.{u}} {c d : C _⦋0⦌}

example (V : AugmentedSimplicialObjectIn C) (f : SSet.Edge c d) (hV : IsCechNerve V)
    (he : V.app (op ⦋1⦌) augmentationEdge = f.edge)
    (hres : IsColimitDiagram (augmentedSimplicialObjectConeEquiv C V)) :
    IsEffectiveEpimorphism f :=
  ⟨V, ⟨hV, he⟩, hres⟩

example : List Lean.Name :=
  [``IsLeftExactAt, ``isLeftExactAt_iff, ``IsLeftExact.isLeftExactAt,
    ``IsGroupoidObject.comp_of_isLeftExactAt, ``isCechNerve_comp_of_isLeftExactAt,
    ``SimplicialObjectRestriction.cospanSquareCorner,
    ``SimplicialObjectRestriction.faceSquareDiagram_corner,
    ``SimplicialObjectRestriction.faceSquareDiagram_comp,
    ``SimplicialObjectRestriction.finite_nerve_faceCospan,
    ``SimplicialObjectRestriction.simplexFaceDiagram_obj_dim,
    ``SimplicialObjectIn.yonedaEquiv_degree,
    ``augmentationPullbackSquare_corner, ``isLimitDiagram_iff_of_areHomotopic,
    ``PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension.areHomotopic,
    ``PointwiseKanExtension.IsPointwiseRelativeRightKanExtension.areHomotopic_op,
    ``IsPointwiseRightKan.areHomotopic_op, ``augmentationEdgeMap,
    ``truncatedAugmentedSimplexIndex_zero_hom_ext,
    ``truncatedAugmentedSimplexIndex_zero_ι_comp_eq,
    ``isSimplicialResolution_iff_isGeometricRealization,
    ``IsCechNerveOf.isSimplicialResolution_iff, ``IsEffectiveEpimorphism.isSimplicialResolution,
    ``isEffectiveEpimorphism_iff_forall, ``IsCechNerveOf.exists_of_areHomotopic,
    ``isEffectiveEpimorphism_iff_of_areHomotopic, ``isEffectiveEpimorphism_of_isIso,
    ``isEffectiveEpimorphism_iff_of_homMk_eq, ``IsEffectiveEpimorphism.map,
    ``IsEffectiveEpimorphism.map_of_isLeftExact]
