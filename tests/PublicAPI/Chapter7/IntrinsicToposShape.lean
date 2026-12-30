module

import HigherToposTheory

-- IntrinsicToposShape (HTT Definition 7.1.6.3)
example : List Lean.Name :=
  [ ``HigherToposTheory.IsInfinityTopos.toSpacesGeometricMorphism
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_inverseImage
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_pushforward
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_of_isInverseImageFunctor
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_toSpacesGeometricMorphism_of_leftAdjoint
  , ``HigherToposTheory.IsInfinityTopos.shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isProSpace_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isLeftExact_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.isAccessibleFunctor_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.areHomotopic_shapeEndofunctor
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShape
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShape_eq_proVertex
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso_toSpacesGeometricMorphism
  , ``HigherToposTheory.IsInfinityTopos.intrinsicShapeIso_trans_shapeIso
  , ``HigherToposTheory.IsInfinityTopos.exists_proSpace_iso_forall_geometricMorphism
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeIso_hom_comp_shapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeIso_hom_comp_shapeMap_assoc
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_eq_comp_shapeMap
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_congr
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_congr_pushforward
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_id_of_areHomotopic
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_identityMorphism
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_comp
  , ``HigherToposTheory.ToposShape.intrinsicShapeMap_comp_assoc
  , ``HigherToposTheory.ToposShape.IsIntrinsicShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIntrinsicShapeEquivalence_iff_isIso
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_iff_isShapeEquivalence
  , ``HigherToposTheory.ToposShape.isShapeEquivalence_iff_isIntrinsicShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_isShapeEquivalence
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_isFullyFaithful
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_inverseImage
  , ``HigherToposTheory.ToposShape.isIso_intrinsicShapeMap_of_categoricalEquivalences_pushforward
  , ``HigherToposTheory.ToposShape.intrinsicShapeIsoOfCategoricalEquivalence
  , ``HigherToposTheory.ToposShape.toposShape_identityMorphism_spaces
  , ``HigherToposTheory.ToposShape.spacesIntrinsicShapeIso
  , ``HigherToposTheory.ToposShape.isFinal_intrinsicShape_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_intrinsicShapeIso
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_intrinsicShapeIso_spaces
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_areHomotopic_shapeEndofunctor
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isFullyFaithful_toSpacesGeometricMorphism
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isIntrinsicShapeEquivalence_toSpacesGeometricMorphism
  , ``HigherToposTheory.ToposShape.hasTrivialShape_iff_isFinal_intrinsicShape ]
