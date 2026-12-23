module

import HigherToposTheory

/-! Public declarations used by the mathematical examples. -/

open CategoryTheory HigherToposTheory SSet

-- Diagram slice adjunction
example : List Lean.Name := [
  ``DiagramSliceAdjunction.exists_rightAdjoint_postcomposition,
  ``DiagramSliceAdjunction.MixedDiagram.isLeftAdjoint_postcomposition,
  ``DiagramSliceAdjunction.MixedDiagram.isAssociatedRight_pullback,
  ``DiagramSliceAdjunction.PullbackAlong.isAssociatedRight_product]
-- CoherentUnstraighteningMovingHom
example : List Lean.Name := [
  ``coherentUnstraighteningRightFibrationFunctor_isEquivalence,
  ``sliceEnrichedMappingRestrictionTo_eq,
  ``coherentUnstraighteningEnrichedHom_isPullback,
  ``coherentUnstraighteningEnrichedHom_gluing_fibration,
  ``coherentUnstraighteningEnrichedHomOnBaseChange,
  ``coherentUnstraighteningEnrichedHom_glue_parameter]

-- The original pushout and its undercategory mapping comparison
example : List Lean.Name :=
  [``PushoutUndercategoryMapping.mappingIso, ``PushoutUndercategoryMapping.top_eq_arrowCone,
    ``PushoutUndercategoryMapping.left_eq_arrowCone, ``PushoutUndercategoryMapping.bottom_eq_arrowCone]

-- Enriched diagram models and good-cell descent
example : List Lean.Name := [
  ``EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel,
  ``EnrichedFunctorCategory.exists_boundedEnrichedDiagramGenerators,
  ``EnrichedFunctorCategory.exists_enrichedPresentabilityRank,
  ``EnrichedFunctorCategory.exists_enrichedStageActions,
  ``EnrichedFunctorCategory.GoodCellSlice.fromSource_toTarget,
  ``EnrichedFunctorCategory.exists_goodCellSlice,
  ``EnrichedFunctorCategory.exists_goodCellSlice_intersection,
  ``EnrichedFunctorCategory.exists_boundedEnrichedDiagram_pushout,
  ``EnrichedFunctorCategory.exists_enrichedDiagramWeakSaturationGenerators,
  ``EnrichedFunctorCategory.exists_enrichedDiagramModelStructures]

-- FiniteProductExtension
example : List Lean.Name := [
  ``FiniteProductEnvelope.fullyFaithfulTheta,
  ``FiniteProductEnvelope.adjunction,
  ``FiniteProductEnvelope.fullyFaithfulExtend,
  ``FiniteProductEnvelope.counit_app_app,
  ``FiniteProductEnvelope.homEquiv_app_projection,
  ``FiniteProductEnvelope.homEquiv_symm_app,
  ``FiniteProductEnvelope.degreewiseEquiv_map,
  ``FiniteProductEnvelope.degreewiseEquiv_simplicialMap]


-- MixedTopologicalCounit
example : List Lean.Name := [
  ``TopologicalCategory.mixedCounitHom_weakEquivalence,
  ``TopologicalCategory.mixedCounit_isGeometricEquivalence,
  ``TopologicalCategory.mixedCounit_obj,
  ``TopologicalCategory.liftNerveIso_vertex]

-- AccessibleSubcategoryLocalGeneration
example : List Lean.Name := [
  ``IsKappaAccessibleSubcategory.eventually_containsSmallFilteredSubcolimits,
  ``isKappaAccessibleSubcategory_iff_eventually_containsSmallFilteredSubcolimits]
-- AccessibleSubcategoryInverseImage
example : List Lean.Name := [
  ``IsKappaAccessibleSubcategory.inverseImage,
  ``ContainsSmallFilteredSubcolimits.inverseImage,
  ``CellTree.restrictCompColimitIso, ``CellTree.ι_restrictCompColimitIso_hom]
-- EffectiveIdempotentRestriction
example : List Lean.Name := [
  ``Idempotent.IsEffective,
  ``effectiveIdempotentCategory,
  ``strongRetractionToEffectiveIdempotent_ι,
  ``trivialKanFibrations_strongRetractionToEffectiveIdempotent,
  ``trivialKanFibrations_strongRetractionRestrictions]
-- Factorization localization
example : List Lean.Name := [
  ``rightClassArrowSubcategory,
  ``exists_factorizationSquare,
  ``IsFactorizationSystem.exists_rightClassArrowSquare,
  ``isIso_map_edgePrecomp_arrowVertex_of_orthogonal,
  ``IsFactorizationSystem.rightClassLocalization,
  ``IsFactorizationSystem.rightClassLocalization_of_orthogonalPrecomp,
  ``arrowOvercategoryIso_hom_projection]
-- Skeletal diagram categories
example : List Lean.Name := [
  ``diagramPoint_pre,
  ``diagramSkeletonLimit,
  ``categoricalFibrations_diagramSkeletonMap,
  ``diagramShape_induction_of_skeleton,
  ``isKappaCompact_diagramPoint_of_vertexwise,
  ``isSmallKappaCompact_diagramPoint_of_vertexwise,
  ``HasSmallKappaFilteredColimits.diagramCategory,
  ``HasSmallKappaFilteredColimits.preserves_diagramRestriction]

-- IdempotentCompleteSlices
example : List Lean.Name := [``idempotentComplete_slices]
-- InitialObjectsHomotopyPullbacks
example : List Lean.Name := [
  ``IsJoyalHomotopyCartesian.initialObjects,
  ``isJoyalHomotopyCartesian_iff_of_fibrantCospan,
  ``HigherToposTheory.isPullback_rightMappingSpaceMap,
  ``joyalPullbackGap_fst,
  ``joyalPullbackGap_snd]
-- ArbitraryBaseFirstFiber
example : Lean.Name := ``simplicialGeometricWeakEquivalences_coherentFirstFiberComparison

-- SmallLeftFibrationClassification
example : List Lean.Name := [
  ``smallLeftFibrationDiagram,
  ``smallLeftFibrationComparison,
  ``smallLeftFibrationComparison_over,
  ``smallLeftFibrationComparison_covariantHEquivalence,
  ``smallLeftFibration_classification,
  ``smallLeftFibrationOppositeAmbientComparison]

-- CatInfinity
example : List Lean.Name := [
  ``catInfinity.vertexEquiv,
  ``catInfinity.edgeEquiv,
  ``catInfinity.homInclusion,
  ``catInfinity.range_homInclusion,
  ``catInfinity.exists_twoSimplex_iff,
  ``mem_equivalenceCore_uliftFunctor_iff]

-- Full factorization systems
example : List Lean.Name := [
  ``factorizationLongEdge,
  ``factorizationTriangleToSquare_comp_leftEdge,
  ``IsFactorizationSystem.categoricalEquivalences_factorizationSquareLeftEdge,
  ``isFactorizationSystem_iff_trivialKanFibrations_factorizationLongEdge]

-- EffectiveIdempotents
example : List Lean.Name := [
  ``effectiveIdempotent_tfae,
  ``idempotent_extends_iff_hasColimit,
  ``idempotent_extends_iff_hasLimit]

-- SourceWeakSaturation
example : List Lean.Name := [
  ``IsSourceWeaklySaturated.of_isIso,
  ``IsSourceWeaklySaturated.comp_mem]

-- ClassicalCWSkeleta
example : List Lean.Name := [
  ``classicalCWSkeletonDiagram,
  ``classicalCWSkeletonCocone,
  ``classicalCW_isClosed_iff_skeleton,
  ``classicalCWSkeletonIsColimit]

-- LeftMappingSpaceFullFaithfulness
example : List Lean.Name := [
  ``leftMappingSpacePostcomp_eq_leftMappingSpaceMap,
  ``SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp]

-- CartesianFiberSequences
example : List Lean.Name := [
  ``trivialKanFibrations_simplicialOvercategoryRelativeComparison_of_leftAnodyne,
  ``isHomotopyCartesian_locallyCartesianFiberSequence]

-- CartesianCategoricalFibrations
example : List Lean.Name := [
  ``IsCartesianFibration.categoricalFibrations,
  ``IsCartesianFibration.categoricalFibrations_of_arbitrary_base]
-- CovariantModelCategory
example : List Lean.Name := [
  ``exists_covariantSimplicialModelCategory,
  ``isSimplicialModelCategory_iff,
  ``sliceSimplicialTensorEnrichedHomIso,
  ``sliceSimplicialCotensorEnrichedHomIso,
  ``isPushout_sliceSimplicialPushoutProduct]

-- CovariantBaseChangeEquivalence
example : List Lean.Name := [
  ``exists_covariantQuillenEquivalence,
  ``covariantHEquivalences_covariantBaseChange_counit]

-- ContravariantModelCategory
example : List Lean.Name := [
  ``exists_contravariantModelCategory,
  ``exists_contravariantQuillenAdjunction,
  ``exists_contravariantSimplicialModelCategory,
  ``overOpSliceSimplicialPushoutProductIso]

-- CartesianFibrations
example : List Lean.Name := [
  ``isCartesianEdge_comp,
  ``isCartesianEdge_of_isCartesianEdge_comp,
  ``isCartesianFibration_iff_shared,
  ``IsCartesianFibration.innerFibration,
  ``isCartesianFibration_tfae]

-- ClassicalCWAttachments
example : List Lean.Name := [
  ``classicalCWDiskChart_image_sphere,
  ``classicalCWAttachment_isPushout,
  ``classicalCWAttachCells,
  ``classicalCWAttachCells_cell_apply]

-- CartesianPrismExtension
example : List Lean.Name := [
  ``HigherToposTheory.exists_lift_lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrism,
  ``HigherToposTheory.lastHornBoundaryPrismEdge,
  ``HigherToposTheory.lastHornPrismEdge,
  ``HigherToposTheory.MarkedSSet.lastHornPrismMarked,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_lastHornPrismMarked,
  ``HigherToposTheory.LastHornPrism.innerStage_eq_collapseHorn]

-- RealizationHausdorff
example : Lean.Name := ``t2Space_realization

-- CategoricalEquivalenceClosure
example : List Lean.Name := [
  ``HigherToposTheory.le_of_hom_homotopyCategory_stdSimplex,
  ``HigherToposTheory.SimplicialMap.not_isCategoricalEquivalence_stdSimplex_δ_one,
  ``HigherToposTheory.SimplicialMap.not_isCategoricalEquivalence_stdSimplex_one_toPoint]

-- RealizedOpenCells
example : List Lean.Name := [
  ``PositiveBarycentric,
  ``exists_positive_realizationPoint,
  ``bijective_positive_realizationPoint,
  ``isEmbedding_positive_realizationPoint]

-- CategoricalIntervals
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalInterval_rightMappingWeight,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_innerAnodyneExtensions,
  ``HigherToposTheory.IsCategoricalInterval.mk',
  ``HigherToposTheory.IsCategoricalInterval.mk_of_isWeaklyContractible,
  ``HigherToposTheory.IsCategoricalInterval.iff_of_quasicategory,
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_nerve_categoryOfSimplices,
  ``HigherToposTheory.IsCategoricalInterval.of_innerAnodyneExtensions_stdSimplex,
  ``HigherToposTheory.isCategoricalInterval_stdSimplex,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_stdSimplex,
  ``HigherToposTheory.rlp_terminal_from_rightMappingSpace_iff_of_categoricalEquivalences,
  ``HigherToposTheory.innerAnodyneExtensions_rightMappingWeightEdge,
  ``HigherToposTheory.rightMappingWeightEdge_app_zero,
  ``HigherToposTheory.rightMappingWeightEdge_app_one]

-- Cofinality
example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_iff_isRightCofinal,
  ``HigherToposTheory.kanComplex_sectionSpace_of_isRightFibration,
  ``HigherToposTheory.exists_isCofinal_comp_not_isCofinal,
  ``HigherToposTheory.isCofinal_and_isRightFibration_iff_trivialKanFibrations,
  ``HigherToposTheory.isCofinal_iff_exists_isRightAnodyne_trivialKanFibrations,
  ``HigherToposTheory.isSmooth_iff_smoothMaps]

-- CofinalUndercategories
example : List Lean.Name := [
  ``HigherToposTheory.IsCofinal.categoricalEquivalences_simplicialUndercategoryRestrict,
  ``HigherToposTheory.IsCofinal.isCategoricalEquivalence_simplicialUndercategoryRestrict]

-- JoinParameterComparison
example : List Lean.Name := [
  ``HigherToposTheory.joinLeftMappingHomEquiv,
  ``HigherToposTheory.joinRightMappingHomEquiv,
  ``HigherToposTheory.joinMappingComparisonTargetHomEquiv,
  ``HigherToposTheory.joinParameterMappingComparison]

-- Filtered
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_of_isFinal,
  ``HigherToposTheory.isKappaFiltered_of_isHFinal]

-- FreeEndomorphismPresentation
example : List Lean.Name := [
  ``FreeEndomorphism.generator_nondegenerate,
  ``FreeEndomorphism.generator_only_nondegenerate_edge,
  ``FreeEndomorphism.presentation_dimension_le_one,
  ``FreeEndomorphism.presentation_innerAnodyne,
  ``FreeEndomorphism.presentation_categoricalEquivalence,
  ``FreeEndomorphism.rightMappingSpaceIsoNat]
-- FilteredPosetTestConverse
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_iff_poset_cone_extension,
  ``HigherToposTheory.IsKappaFiltered.extend_posetNerve,
  ``HigherToposTheory.isKappaFiltered_of_poset_cone_extension]

-- HFinalContractibility
example : List Lean.Name := [
  ``simplicialGeometricWeakEquivalences_realizedHom_toPoint_iff,
  ``SimplicialMap.isHFinal_of_isFinal_of_fiberToStraightening]

-- HFinalVertexSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.hFinal_eq_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_hFinal,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_hFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_hFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_hFinal_isEmpty_or_contractibleKan]

-- HomotopyCartesianSquares
example : List Lean.Name := [
  ``isHomotopyCartesian_iff_forall,
  ``isHomotopyCartesian_iff_of_kanCospan,
  ``isHomotopyCartesian_flip_iff]

-- IntervalMappingSpaces
example : List Lean.Name := [
  ``HigherToposTheory.eq_of_isPushout_of_notMem_range,
  ``HigherToposTheory.isPushout_rightMappingIntervalCollapse,
  ``HigherToposTheory.rightMappingIntervalCollapse_eq_coneLeg,
  ``HigherToposTheory.exists_eq_stdSimplex_map_comp_rightMappingIntervalCollapse,
  ``HigherToposTheory.eq_of_tensorHomOf_comp_rightMappingIntervalCollapse,
  ``HigherToposTheory.rightMappingIntervalMap_bijective,
  ``HigherToposTheory.rightMappingIntervalEquiv,
  ``HigherToposTheory.rightMappingIntervalEquiv_symm_rightMappingIntervalMap,
  ``HigherToposTheory.isIso_rightMappingIntervalSimplex,
  ``HigherToposTheory.rightMappingIntervalSpaceIso,
  ``HigherToposTheory.rightMappingIntervalSpaceIso_hom_naturality,
  ``HigherToposTheory.isWeaklyContractible_nerve_shapedOver_intervalShape_rightMappingInterval,
  ``HigherToposTheory.intervalShapeToSimplex,
  ``HigherToposTheory.intervalShapeEquivalence,
  ``HigherToposTheory.isWeaklyContractible_nerve_shapedOver_intervalShape_of_rlp,
  ``HigherToposTheory.IsCategoricalInterval.isWeaklyContractible_nerve_shapedOver_intervalShape]

-- LocallyCartesianConsequences
example : List Lean.Name := [
  ``IsCartesianEdge.exists_triangle,
  ``IsLocallyCartesianEdge.exists_triangle,
  ``baseChangeMap_fst,
  ``baseChangeMap_snd,
  ``isPullback_baseChangeMap,
  ``isLocallyCartesianEdge_baseChangeMap_iff,
  ``isLocallyCartesianEdge_first_iff_long_of_fiberwise,
  ``isLocallyCartesianFibration_of_fiberwise,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_triangle]

-- LocallyCartesianFibrations
example : List Lean.Name := [
  ``quasicategory_stdSimplex,
  ``isCartesianEdge_of_forall_lastOuterHorn_factor,
  ``isCartesianEdge_of_forall_stdSimplex,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_factor,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_quasicategory,
  ``IsCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge,
  ``IsCartesianFibration.isLocallyCartesianEdge_iff,
  ``isLocallyCartesianEdge_const,
  ``IsCartesianFibration.isCartesianEdge_const,
  ``IsCartesianFibration.isCartesianEdge_first_iff_long,
  ``stdSimplex_edge_eq_mkOfLe,
  ``stdSimplex_edge_eq_of_apply_eq,
  ``stdSimplex_two_edge_cases,
  ``stdSimplex_one_edge_cases,
  ``IsCartesianFibration.isCartesianEdge_comp_of_apply_eq,
  ``mem_cartesianEdgeSubcomplex_iff,
  ``IsCartesianFibration.mem_cartesianEdgeSubcomplex_iff,
  ``isCartesianEdge_comp_cartesianEdgeSubcomplex_ι,
  ``range_le_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isCartesianEdge_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.innerFibration_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isRightFibration_cartesianEdgeSubcomplex,
  ``IsCartesianFibration.isLocallyCartesianFibration,
  ``isCartesianEdge_of_isLocallyCartesianEdge_of_comp_eq_id,
  ``isLocallyCartesianEdge_iff_isCartesianEdge_pullback,
  ``IsCartesianEdge.isLocallyCartesianEdge_first_iff_long,
  ``isLocallyCartesianEdge_long_of_first_of_forall_iff,
  ``isLocallyCartesianEdge_of_forall_long_of_first,
  ``IsCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``subsingleton_simplicialOvercategoryFiber_stdSimplex,
  ``le_of_simplicialOvercategoryFiber_stdSimplex,
  ``nonempty_simplicialOvercategoryFiber_stdSimplex,
  ``simplicialOvercategoryFiberHomEquiv_change_id,
  ``isPullback_simplicialOvercategoryFiberChange,
  ``simplicialOvercategoryFiberHomEquiv_restrict_self,
  ``cartesianEdgeFiberSquareTop_comp_simplicialOvercategoryFiberChange,
  ``trivialKanFibrations_cartesianEdgeFiberSquareTop_of_isPullback,
  ``trivialKanFibrations_cartesianEdgeFiberSquareTop_iff,
  ``trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne,
  ``isCartesianEdge_of_forall_long_of_first_stdSimplex,
  ``IsLocallyCartesianFibration.of_isPullback,
  ``forall_long_of_first_of_isPullback,
  ``IsLocallyCartesianFibration.isCartesianEdge_of_forall_long_of_first,
  ``IsLocallyCartesianFibration.isCartesianEdge_tfae,
  ``IsLocallyCartesianFibration.isCartesianEdge_of_isLocallyCartesianEdge_of_forall_long,
  ``IsLocallyCartesianFibration.isCartesianFibration_tfae]

-- MappingPathFactorization
example : List Lean.Name := [
  ``pathEndpoints_apply,
  ``fibration_singular_pathEndpoints,
  ``mappingPathSpace,
  ``mappingPathIncl_end,
  ``mappingPathHomotopyEquiv_toFun,
  ``fibration_singular_mappingPathEnd,
  ``mappingPathEnd_weakHomotopyEquivalence_iff,
  ``mappingPathEnd_hasLiftingProperty]

-- MarkedPrismGenerators
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.markedPrismInclusions_le_markedAnodyne]

-- RealizedRelativePathLifting
example : List Lean.Name := [
  ``liftRealizedPrism,
  ``relativePathTarget,
  ``relativePathMap_apply,
  ``relativePathMap_hasLiftingProperty]

-- NecklaceColimit
open HigherToposTheory.NecklaceShape in
example : List Lean.Name := [
  ``isIso_of_bijective_obj,
  ``ShapedOver.isTerminalMkOfMono,
  ``coherentToNecklaceHomCategory_comp_necklaceHomCategoryToCoherent,
  ``necklaceHomCategoryIso,
  ``isIso_necklaceHomToRealized]

-- NecklaceReplacement
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_intervalShape',
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget_necklaceShape]

-- QuillenTheoremA
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map,
  ``HigherToposTheory.isWeaklyContractible_iff_shared,
  ``HigherToposTheory.isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences,
  ``HigherToposTheory.isWeaklyContractible_iff_of_iso,
  ``HigherToposTheory.isCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.isLeftCofinal_iff_isWeaklyContractible_pullback,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_trivialKanFibrations,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isRightAnodyne,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_of_isCofinal,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_of_isWeaklyContractible]

-- RightAnodyneJoins
example : List Lean.Name := [
  ``HigherToposTheory.fibration_simplicialUndercategoryRelativeComparison_of_isRightFibration,
  ``HigherToposTheory.isRightAnodyne_of_isPushout_join_anodyne,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_point,
  ``HigherToposTheory.isRightAnodyne_simplicialJoin_map_of_anodyne_vertex,
  ``HigherToposTheory.isWeaklyContractible_of_anodyne_vertex]

-- RightMappingComparison
open LeanFormalizations LeanFormalizations.Quasicategories.RightMappingComparison in
example : List Lean.Name := [
  ``rightMappingSpaceHomEquiv_naturality,
  ``rightMappingSpaceMap_homEquiv,
  ``rightMappingSpaceIso_probe,
  ``rightMappingSpaceIso_naturality]

-- CoherentRealizationComponents
example : List Lean.Name := [
  ``HigherToposTheory.componentCoforkIsColimit,
  ``HigherToposTheory.coherentRealizationComponentsIso,
  ``HigherToposTheory.coherentRealization_isEssentiallySurjective_iff]

-- CoherentRealizationHoms
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.isFullyFaithful_iff,
  ``HigherToposTheory.localizedCoherentHomEquiv_naturality,
  ``HigherToposTheory.SimplicialMap.IsFullyFaithful.isEquivalence_iff]

-- DiagramDecompositionRetraction
example : List Lean.Name := [
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.KF,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfEvaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludePrefix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.kfIncludeBookSuffix_evaluation,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.fromBook_toBook,
  ``HigherToposTheory.DiagramDecompositionRetraction.Assembly.toBook_fromBook]

-- FinalVertexSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.stronglyFinal_iff_isFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_iff,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategory_stronglyFinal_eq_bot_or_contractibleKan,
  ``HigherToposTheory.isEmpty_fullSubcategoryPullback_stronglyFinal_iff,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_contractibleKan,
  ``HigherToposTheory.fullSubcategoryPullback_stronglyFinal_isEmpty_or_contractibleKan]

-- FullSubcategory
example : List Lean.Name := [
  ``HigherToposTheory.mem_fullSubcategory_obj_zero,
  ``HigherToposTheory.fullSubcategoryPullbackIso,
  ``HigherToposTheory.fullSubcategoryPullbackIso_hom_fst,
  ``HigherToposTheory.quasicategoryFullSubcategoryPullbackIso]

-- EnrichedExponentialComparison
example : List Lean.Name := [
  ``enrichedExpComparison,
  ``uncurry_enrichedExpComparison,
  ``enrichedExpComparison_curry',
  ``enrichedFunctorOfExpComparison,
  ``enrichedExpComparison_functor_comp,
  ``enrichedExpComparison_naturality,
  ``isIso_enrichedExpComparison_adjoint]

-- GeometricHomotopyEnrichment
example : List Lean.Name := [
  ``HigherToposTheory.cgTensor_components_bijective,
  ``HigherToposTheory.cgTensor_homotopyGroup_bijective,
  ``HigherToposTheory.cgWeakEquivalences_tensor,
  ``HigherToposTheory.isIso_geometricHomotopyFunctor_map]

-- CompactlyGeneratedExponentials
example : List Lean.Name := [
  ``compactlyGenerated_prod_of_compactHausdorff,
  ``cgFunctionSpace,
  ``cgEvaluate_apply,
  ``cgCurry_apply,
  ``cgUncurry_apply,
  ``cgFunctionAdjunction,
  ``cgMonoidalClosed]

-- GeometricHomotopyPoints
example : List Lean.Name := [
  ``HigherToposTheory.localizedPoint_eq_iff,
  ``HigherToposTheory.localizedPointEquiv,
  ``HigherToposTheory.localizedPointEquiv_naturality,
  ``HigherToposTheory.geometricUnitHomEquiv_apply]

-- MonotoneCoupling
example : List Lean.Name := [
  ``HigherToposTheory.MonotoneCoupling.rectangle_eq_min,
  ``HigherToposTheory.MonotoneCoupling.eq_coupling,
  ``HigherToposTheory.MonotoneCoupling.existsUnique_coupling]

-- ParameterizedTopologicalMappingSpaces
example : List Lean.Name := [
  ``cgParameterizedMappingSpace,
  ``cgRealizedMappingSimplexEquiv_apply,
  ``cgRealizedMappingSimplexEquiv_naturality,
  ``cgRealizedMappingSpaceIso_hom_app,
  ``cgRealizedMappingSpaceIso_natural,
  ``cgRealizedMappingSpace_kanComplex]

-- RealizationProductProbes
example : List Lean.Name := [
  ``HigherToposTheory.isIso_prodComparison_stdSimplex_left,
  ``HigherToposTheory.bijective_prodComparison_probe,
  ``HigherToposTheory.existsUnique_realizationProduct_probe]

-- RealizedStandardProducts
example : List Lean.Name := [
  ``HigherToposTheory.compactSpace_realization,
  ``HigherToposTheory.isIso_prodComparison_stdSimplex,
  ``HigherToposTheory.realizedStandardProductHomeo_apply]

-- RealizedCWComplexes
example : List Lean.Name := [
  ``RealizedSimplex.mem_boundaryPoints,
  ``RealizedSimplex.range_boundary,
  ``RealizedSimplex.boundaryArrowIso,
  ``realizationCW,
  ``realizationCW_filtration,
  ``realizationCWCellsEquiv,
  ``realizationCWCellsEquiv_dim,
  ``finite_realizationCWCells]

open scoped Simplicial in
example (n : ℕ) (z : |(Δ[n] : SSet.{0})|) :
    z ∈ Set.range (toTop.map (SSet.boundary.{0} n).ι) ↔
      ∃ j, (⦋n⦌.toTopHomeo z).weights j = 0 := by
  rw [RealizedSimplex.range_boundary]
  exact RealizedSimplex.mem_boundaryPoints (⦋n⦌.toTopHomeo z)

-- SimplicialGeometricComponents
example : List Lean.Name := [
  ``HigherToposTheory.realizationComponentEquiv,
  ``HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff,
  ``HigherToposTheory.SimplicialFunctor.IsFullyFaithful.bijective_mapπ₀]

-- SimplicialGeometricEnrichment
example : List Lean.Name := [
  ``HigherToposTheory.realizedTensor_homotopyGroup_bijective,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_tensor,
  ``HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff_geometric]

-- SimplicialExponentialHomotopy
example : List Lean.Name := [
  ``simplicialHomotopyPostcompose,
  ``simplicialHomotopyRestrict,
  ``hasSimplicialHomotopyInverse_ihom_map,
  ``hasSimplicialHomotopyInverse_pre_app,
  ``simplicialGeometricWeakEquivalences_ihom_map,
  ``simplicialGeometricWeakEquivalences_pre_app,
  ``simplicialGeometricWeakEquivalences_ihom_map_cgRealizationUnit]

-- SimplicialLocalizedVertices
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_stdSimplex,
  ``HigherToposTheory.localizedSimplexEquiv,
  ``HigherToposTheory.localizedSimplexEquiv_map]

-- SimplicialOrdinaryAction
example : List Lean.Name := [
  ``HigherToposTheory.localizedSimplexProduct_apply,
  ``HigherToposTheory.SimplicialFunctor.localizedHomEquiv_comp,
  ``HigherToposTheory.SimplicialFunctor.isEssentiallySurjective_iff,
  ``HigherToposTheory.SimplicialFunctor.IsFullyFaithful.isEquivalence_iff]

-- StrongFinality
example : List Lean.Name := [
  ``HigherToposTheory.trivialKanFibrations_simplicialOvercategoryProjection_iff_rightMappingSpace,
  ``HigherToposTheory.isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection]

-- RealizedWhitehead
example : List Lean.Name := [
  ``singularAdjointHomotopy,
  ``realizationAdjointHomotopy,
  ``homotopic_iff_singularAdjoint,
  ``realizedHomotopic_postcomp_surjective,
  ``realizedHomotopic_postcomp_injective,
  ``realizedWhitehead_toFun,
  ``realizedSingularCounitHomotopyEquiv_toFun]

-- TopologicalEquivalenceCriterion
example : List Lean.Name := [
  ``HigherToposTheory.TopologicalCategory.isGeometricEquivalence_iff,
  ``HigherToposTheory.TopologicalCategory.pathComponentFunctor_geometric_map]

-- CartesianBaseChangeEquivalenceImports
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalEquivalence_pullback_fst_of_isCartesianFibration]

-- CategoricalEquivalenceClosureImports
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_isIso,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.id,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.comp,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_precomp,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_postcomp,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_innerAnodyneExtensions,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_quasicategoryReplacementUnit,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_iff_quasicategoryReplacement_map]

-- CategoricalEquivalenceComparisonImports
example : List Lean.Name := [
  ``HigherToposTheory.rlp_monomorphisms_rightMappingSpaceMap,
  ``HigherToposTheory.SimplicialMap.isEssentiallySurjective_of_rlp_monomorphisms,
  ``HigherToposTheory.SimplicialMap.isFullyFaithful_of_rlp_monomorphisms_of_rightMappingComparison,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms_of_rightMappingComparison,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_rlp_monomorphisms,
  ``HigherToposTheory.SimplicialMap.isCategoricalEquivalence_of_categoricalEquivalences_of_fiberToStraightening]

-- CofinalityImports
example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_iff_trivialKanFibrations_of_isRightFibration]

-- FilteredImports
example : List Lean.Name := [
  ``HigherToposTheory.hasCardinalLT_nonDegenerate_of_epi,
  ``HigherToposTheory.isKappaFiltered_iff_subcomplex,
  ``HigherToposTheory.isKappaFiltered_lift_iff,
  ``HigherToposTheory.isKappaLeftExact_iff_op]

-- SimplicialJoin
example : List Lean.Name := [
  ``simplicialJoinStdIso_inl,
  ``simplicialJoinStdIso_inr,
  ``simplicialJoinInl_naturality,
  ``simplicialJoinInr_naturality,
  ``simplicialUndercategoryHomEquiv,
  ``simplicialUndercategoryHomEquiv_naturality]

-- StrongInitialityImports
example : List Lean.Name := [
  ``HigherToposTheory.isInitial_iff_isFinal_op,
  ``HigherToposTheory.isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection]

-- CartesianExponentials
example : List Lean.Name := [
  ``HigherToposTheory.isCartesianFibration_ihom_map,
  ``HigherToposTheory.MarkedSSet.flatExp_natural,
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_ihom_map]

-- CartesianFibrations
example : List Lean.Name := [
  ``LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion,
  ``HigherToposTheory.isCartesianFibration_of_isIso,
  ``HigherToposTheory.isCartesianFibration_of_isPullback,
  ``HigherToposTheory.isCartesianFibration_comp]

-- CategoricalEquivalenceConverse
example : List Lean.Name := [
  ``HigherToposTheory.IsofibrationKernel.of_categoricalEquivalences]

-- CategoryOfSimplices
example : List Lean.Name := [
  ``HigherToposTheory.CategoryOfSimplices.cone_obj_dim,
  ``HigherToposTheory.CategoryOfSimplices.cone_map_hom_left,
  ``HigherToposTheory.CategoryOfSimplices.baseFace_coneSimplex,
  ``HigherToposTheory.CategoryOfSimplices.toCone_app_hom_left,
  ``HigherToposTheory.CategoryOfSimplices.apexToCone_app_hom_left,
  ``HigherToposTheory.CategoryOfSimplices.map_comp]

-- CategoryOfSimplicesComma
example : List Lean.Name := [
  ``HigherToposTheory.CategoryOfSimplices.toComma_comp_costructuredArrowMap,
  ``HigherToposTheory.CategoryOfSimplices.fromComma_comp_map,
  ``HigherToposTheory.CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_iff,
  ``HigherToposTheory.isWeaklyContractible_nerve_categoryOfSimplices_rightMappingSpace,
  ``HigherToposTheory.CategoryOfSimplices.isWeaklyContractible_nerve_smallComma_rightMappingSpace]

-- CofinalComposition
example : List Lean.Name := [
  ``HigherToposTheory.isCofinal_comp_iff,
  ``HigherToposTheory.IsCofinal.whiskerLeft]

-- Cofinality
example : List Lean.Name := [
  ``HigherToposTheory.isRightFibration_ihom_map,
  ``HigherToposTheory.rightFibrations_ihom_map]

-- CoherentRealizationJoin
example : List Lean.Name := [
  ``HigherToposTheory.coherentRealizationJoinComparison_naturality]

-- CovariantModelStructure
example : List Lean.Name := [
  ``HigherToposTheory.simplicialRelativeLeftConeBase_idIso_hom,
  ``HigherToposTheory.simplicialRelativeLeftConeIdIso_apex]

-- EquivalenceCore
example : List Lean.Name := [
  ``HigherToposTheory.isGreatest_equivalences_equivalenceCore,
  ``HigherToposTheory.equivalenceCore_kanComplex,
  ``HigherToposTheory.bijective_comp_equivalenceCore_ι]

-- Filtered
example : List Lean.Name := [
  ``HigherToposTheory.isKappaFiltered_iff_shared,
  ``HigherToposTheory.isKappaRightExact_lift_iff,
  ``HigherToposTheory.isKappaFiltered_idem,
  ``HigherToposTheory.isKappaFiltered_of_retraction,
  ``HigherToposTheory.isKappaRightExact_iff_shared]

-- GeometricKanComparison
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]

-- GrothendieckSimplices
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_nerveMap_diagramSimplicesComparison_of_fiber,
  ``HigherToposTheory.diagramSimplicesLastVertex_comp_const_map,
  ``HigherToposTheory.nerveMap_diagramSimplicesMap_comp_diagramSimplicesLastVertex,
  ``HigherToposTheory.diagramSimplicesZigzagIso_hom_comp_toKanHomotopyCategory_map,
  ``HigherToposTheory.diagramSimplicesZigzagIso_comp]

-- InfinityColimits
example : List Lean.Name := [
  ``HigherToposTheory.isInfinityColimit_iff_isColimitCocone,
  ``HigherToposTheory.isInfinityLimit_iff_isLimitCone,
  ``HigherToposTheory.simplicialUndercategoryOvercategoryIso_hom_projection]

-- InitialObjectDuality
example : List Lean.Name := [
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_isInitial,
  ``HigherToposTheory.SimplicialMap.isInitial_of_isHInitial,
  ``HigherToposTheory.SimplicialMap.IsHInitial.of_isInitial,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_isHFinal_op,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_weakEquivalence,
  ``HigherToposTheory.SimplicialMap.isHInitial_iff_of_innerAnodyneExtensions,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_of_innerAnodyneExtensions]

-- LastVertexMap
example : List Lean.Name := [
  ``HigherToposTheory.CategoryOfSimplices.overLast_comp_map,
  ``HigherToposTheory.categoryOfSimplicesLastVertex_naturality,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex]

-- MarkedAnodyneOvercategories
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_toSharp_iff,
  ``HigherToposTheory.JoinLiftingProblem.hasLift_of_underCommSq,
  ``HigherToposTheory.JoinLiftingProblem.hasLift_of_ofOvercategory,
  ``HigherToposTheory.JoinLiftingProblem.hasLift_of_isCartesianEdge]

-- MarkedLimits
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.tensorHom_hom,
  ``HigherToposTheory.isStableUnderCoproducts_of_isStableUnderTransfiniteComposition,
  ``HigherToposTheory.MarkedSSet.markedAnodyne_iff]

-- MarkedMappingSpaces
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.flatMap_eq,
  ``HigherToposTheory.MarkedSSet.flatMapOverEquiv_apply_coe,
  ``HigherToposTheory.MarkedSSet.sharpMapOver_eq_preimage,
  ``HigherToposTheory.MarkedSSet.quasicategory_flatMapOver_natural,
  ``HigherToposTheory.MarkedSSet.isGreatest_kanSubcomplex_sharpMapOver_natural,
  ``HigherToposTheory.MarkedSSet.trivialKanFibrations_flatMapOverPrecomp_natural,
  ``HigherToposTheory.MarkedSSet.flatMapOverEquiv_comp_precomp]

-- MarkedOpposite
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.oppositeFunctor_map_hom,
  ``HigherToposTheory.MarkedSSet.hasLiftingProperty_oppositeFunctor_map_iff]

-- MarkedPushoutProducts
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.markedAnodyne_pushoutObjObj_ι]

-- MarkedRelativeNerve
example : List Lean.Name := [
  ``HigherToposTheory.markedRelativeNerve,
  ``HigherToposTheory.markedRelativeNerve_obj,
  ``HigherToposTheory.markedRelativeNerve_edgeTargetValue_const_mem,
  ``HigherToposTheory.mem_markedRelativeNerve_iff,
  ``HigherToposTheory.markedRelativeNerveProjection,
  ``HigherToposTheory.markedRelativeNerveProjection_hom,
  ``HigherToposTheory.markedRelativeNerveProjection_edge,
  ``HigherToposTheory.markedRelativeNerveMap,
  ``HigherToposTheory.markedRelativeNerveMap_hom,
  ``HigherToposTheory.markedRelativeNerveMap_projection,
  ``HigherToposTheory.markedRelativeNerveMap_id,
  ``HigherToposTheory.markedRelativeNerveMap_comp,
  ``HigherToposTheory.markedRelativeNerve_edgeTargetValue_naturality,
  ``HigherToposTheory.markedRelativeNerveFunctor,
  ``HigherToposTheory.markedRelativeNerveFunctor_obj_hom,
  ``HigherToposTheory.markedRelativeNerveFunctor_map_left]

-- MarkedSimplicialSets
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.rlp_markedAnodyne_iff,
  ``HigherToposTheory.MarkedSSet.cartesianConditions_naturalHom]

-- MarkingSquare
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.markedAnodyne_pushoutProduct_markedPrismInclusion_flat_boundary]

-- MinimalInnerFibrations
example : List Lean.Name := [
  ``HigherToposTheory.IsHomotopicRelOver.refl,
  ``HigherToposTheory.isHomotopicRelOver_const_of_invStruct,
  ``HigherToposTheory.quasicategory_of_innerFibration_stdSimplex,
  ``HigherToposTheory.isMinimalInnerFibration_iff_forall_stdSimplex,
  ``HigherToposTheory.IsMinimalQuasicategory.isIso_of_naturallyEquivalent_comp,
  ``HigherToposTheory.IsMinimalQuasicategory.isIso_of_categoricalEquivalences]

-- MinimalModels
example : List Lean.Name := [
  ``HigherToposTheory.isHomotopicRelBoundary_equivalence,
  ``HigherToposTheory.IsHomotopicRelBoundary.eq_of_mem_degenerate,
  ``HigherToposTheory.range_le_minimalModel_iff]

-- NecklaceColimit
example : List Lean.Name := [
  ``HigherToposTheory.ι_necklaceHomToRealized,
  ``HigherToposTheory.necklaceHomToRealized_comp_realizedToNecklaceHom,
  ``HigherToposTheory.realizedToNecklaceHom_comp_necklaceHomToRealized,
  ``HigherToposTheory.necklaceNerveMap_comp_map_necklaceHomToCoherent]

-- NecklaceCubes
example : List Lean.Name := [
  ``HigherToposTheory.isWeaklyContractible_realizedHom_necklace]

-- NecklaceHomCategory
example : List Lean.Name := [
  ``HigherToposTheory.necklaceHomId_necklaceHomMap,
  ``HigherToposTheory.necklaceHomComp_necklaceHomMap]

-- NecklaceIntervals
example : List Lean.Name := [
  ``HigherToposTheory.toSegment_comp_subinterval,
  ``HigherToposTheory.necklace_hom_ext,
  ``HigherToposTheory.toHom_app_necklaceInterval]

-- NecklaceMaps
example : List Lean.Name := [
  ``HigherToposTheory.necklaceVertexHom_necklaceInclusion,
  ``HigherToposTheory.ι_comp_stdSimplex_map_necklaceVertexHom]

-- NecklaceNormalForm
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_rightMappingComparison]

-- NecklaceReplacement
example : List Lean.Name := [
  ``HigherToposTheory.innerAnodyneExtensions_innerReplacementUnit,
  ``HigherToposTheory.innerFibrations_innerReplacement_hom,
  ``HigherToposTheory.isCategoricalInterval_replacementIter_innerReplacement]

-- NecklaceRightMapping
example : List Lean.Name := [
  ``HigherToposTheory.rightMappingIntervalMap_stdSimplex_map,
  ``HigherToposTheory.rightMappingSimplexHom_postcomp,
  ``HigherToposTheory.isWeaklyContractible_realizedHom_rightMappingInterval]

-- NecklaceStrictFibers
example : List Lean.Name := [
  ``HigherToposTheory.FlaggedOver.isWeaklyContractible_nerve_comparisonFiber_iff,
  ``HigherToposTheory.FlaggedNecklace.realizedSimplex_ofRealizedSimplex,
  ``HigherToposTheory.isConnected_comparisonFiber_shapedOverCocone,
  ``HigherToposTheory.FlaggedOver.isConnected,
  ``HigherToposTheory.isConnected_comparisonFiber_of_isColimit,
  ``HigherToposTheory.FlaggedOver.flankificationAdjunction_counit_app,
  ``HigherToposTheory.FlaggedOver.isWeaklyContractible_nerve_of_flanked]

-- NecklaceWedges
example : List Lean.Name := [
  ``HigherToposTheory.NecklaceShape.dim_append,
  ``HigherToposTheory.NecklaceShape.append_nil,
  ``HigherToposTheory.NecklaceShape.append_assoc,
  ``HigherToposTheory.NecklaceShape.nilWedgeIso_inv_hom,
  ``HigherToposTheory.NecklaceShape.wedgeNilIso_inv_hom,
  ``HigherToposTheory.NecklaceShape.wedgeAssocIso_hom_comp_wedgeDesc]

-- Presheaves
example : List Lean.Name := [
  ``HigherToposTheory.presheaves.quasicategory,
  ``HigherToposTheory.presheaves_eq_presheavesWith]

-- FilteredHomotopyPullbackColimits
example : List Lean.Name := [
  ``withTerminalComparison,
  ``withTerminalComparison_naturality,
  ``withTerminalComparison_weakEquivalence_iff_derived,
  ``withTerminalComparison_weakEquivalence_iff_projectiveResolution,
  ``KanDiagramCospanReplacement.exists_anodyne,
  ``isProjectiveKanHomotopyPullback_iff_diagramWeakEquivalence,
  ``isProjectiveKanHomotopyPullback_iff_projectiveWeakEquivalence,
  ``KanDiagramCospanReplacement.projectiveModelFibrations,
  ``withTerminalComparison_weakEquivalence_of_homotopyPullback,
  ``IsProjectiveKanQuillenHomotopyPullback,
  ``isProjectiveKanQuillenHomotopyPullback_iff,
  ``IsProjectiveKanHomotopyColimit,
  ``isProjectiveKanHomotopyColimit_iff,
  ``isProjectiveKanHomotopyColimit_of_homotopyPullback]

-- RightExactHInitial
example : List Lean.Name := [
  ``HigherToposTheory.IsKappaRightExact.isHInitial_image]

-- RightMappingComparisonConsequences
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_fiberToStraightening_sliceProjection,
  ``HigherToposTheory.SimplicialMap.isHFinal_iff_isFinal,
  ``HigherToposTheory.SimplicialMap.isHFinal_of_isFinal,
  ``HigherToposTheory.SimplicialMap.isHInitial_of_isInitial,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences,
  ``HigherToposTheory.SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms]

-- RightMappingComparisonSquare
example : List Lean.Name := [
  ``HigherToposTheory.nerveMap_diagramSimplicesReindex_comp_diagramSimplicesLastVertex,
  ``HigherToposTheory.shapedSimplicesLastVertex_comp_rightMappingComparison,
  ``HigherToposTheory.NecklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_rightMappingComparison,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isWeaklyContractible_nerve_shapedOver_rightMappingInterval,
  ``HigherToposTheory.NecklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_nerveMap_necklaceRightForget,
  ``HigherToposTheory.NecklaceStrictFibersContractible.simplicialGeometricWeakEquivalences_fiberToStraightening,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isHFinal_iff_isFinal,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isCategoricalEquivalence_of_categoricalEquivalences,
  ``HigherToposTheory.NecklaceStrictFibersContractible.isCategoricalEquivalence_of_rlp_monomorphisms]

-- RightMappingLeftColumn
example : List Lean.Name := [
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_shapedSimplicesForget_comp_lastVertex,
  ``HigherToposTheory.toKanHomotopyCategory_map_forget_comp_shapedSimplicesZigzagIso_hom,
  ``HigherToposTheory.shapedSimplicesCocone_app_comp_rightMappingComparison]

-- FatSliceEndpointPullbacks
example : List Lean.Name := [
  ``fatSliceEndpointRestrictions,
  ``fatUndercategoryEndpointValues,
  ``fatUndercategoryCylinder,
  ``isPullback_fatUndercategoryEndpoints,
  ``fatOvercategoryEndpointValues,
  ``fatOvercategoryCylinder,
  ``isPullback_fatOvercategoryEndpoints]

-- TopologicalHomotopyFiberProducts
example : List Lean.Name := [
  ``PathSpacePullback.ofStrict,
  ``TopologicalCategory.homotopyFiberProductPresheaf,
  ``TopologicalCategory.homotopyFiberProductComparison_apply_point,
  ``TopologicalCategory.HomotopyFiberProduct.fromStrictCone_spec,
  ``TopologicalCategory.HomotopyFiberProduct.fromStrictCone_unique,
  ``TopologicalCategory.HomotopyFiberProduct.toHomotopyCategoryPullback_fst,
  ``TopologicalCategory.HomotopyFiberProduct.toHomotopyCategoryPullback_snd]

-- LocalizationColimits
example : List Lean.Name := [
  ``AdjunctionUnitTransformation.opCounit,
  ``AdjunctionUnitTransformation.isEquivalenceCylinder_whisker_opCounit,
  ``IsQuasicategoryLeftAdjoint.localizationColimit,
  ``IsLocalizationFunctor.hasColimitsOfShape]
-- IdempotentCompletionInitial
example : List Lean.Name := [
  ``isWeaklyContractible_of_fullyFaithful_of_edge_to_initial,
  ``isWeaklyContractible_of_fullyFaithful_of_retractDense]
-- FullKappaSmallColimits and DiagramDecompositionColimitComparison
example : List Lean.Name :=
  [ ``natSkeletalDiagram
  , ``isColimit_natSkeletalCocone
  , ``exists_skeletalDecomposition_colimit_of_natSpine
  , ``exists_isColimitDiagram_of_admitsKappaSmallCoproducts
  , ``isKappaClosed_of_admitsKappaSmallCoproducts
  , ``DiagramDecomposition.trivialKanFibrations_colimitComparison_of_simplexLiftConditions
  , ``DiagramDecomposition.exists_colimit_at_iff_of_simplexLiftConditions
  ]

-- CoequalizerCoproductColimits
example : List Lean.Name :=
  [ ``HigherToposTheory.AdmitsCoequalizers
  , ``HigherToposTheory.hasCardinalLT_coequalizerShape
  , ``HigherToposTheory.CoequalizerCoproductColimits.ι_quotientπ_hornQuotientIso
  , ``HigherToposTheory.CoequalizerCoproductColimits.join_ι_quotientπ_hornQuotientIso
  , ``HigherToposTheory.CoequalizerCoproductColimits.exists_pushoutConeComparison
  , ``HigherToposTheory.CoequalizerCoproductColimits.admitsPushouts_of_admitsCoequalizers
  , ``HigherToposTheory.isKappaClosed_iff_admitsCoequalizers_and_admitsKappaSmallCoproducts
  ]
-- HTT Proposition 6.1.4.2
example : List Lean.Name :=
  [ ``selfPullbackCospanIndex
  , ``augmentationPullbackSquare_base
  , ``GroupoidResolution.exists_exhibitsGroupoidResolution_of_effective
  , ``isLimitDiagram_coequalizer_selfPullback
  ]

open AugmentedParallelPair in
example {C : SSet.{u}} {U : index.{u} ⟶ C}
    (hU : IsColimitDiagram (coequalizerConeIndex ≫ U)) : IsCoequalizerDiagram U :=
  (isCoequalizerDiagram_iff_isColimitDiagram U).2 hU

-- Representable right fibrations (HTT 4.4.4.5)
example : List Lean.Name := [
  ``representableRightFibration_ambient_tfae,
  ``representableRightFibration_ambient_tfae_of_categoricalEquivalence,
  ``representableRightFibration_tfae,
  ``isHFinal_iff_contravariantHEquivalences_rightFibrationPointInclusion,
  ``rightFibrationClassifierRepresentingMap_eq_action,
  ``rightFibrationClassifierValuePoint_comp_fiberComparison]
-- RelativeNerveLeftAdjoint
example : List Lean.Name := [
  ``RelativeNerve.LeftAdjointSimplex.equiv,
  ``RelativeNerve.leftAdjointFunctor,
  ``RelativeNerve.leftAdjointUnit,
  ``RelativeNerve.leftAdjointCounit,
  ``RelativeNerve.adjunction,
  ``RelativeNerve.strictFiberToLeftAdjointValueNatTrans,
  ``RelativeNerve.simplicialGeometricWeakEquivalences_strictFiberToLeftAdjointValue,
  ``RelativeNerve.simplicialGeometricWeakEquivalences_counit_app]

-- KappaCofinalUndercategoryMap
example : List Lean.Name := [
  ``kappaCofinal_simplicialUndercategoryPostcomp,
  ``IsKappaCofinal.simplicialUndercategoryPostcomp,
  ``simplicialUndercategoryIteratedPostcompIso,
  ``simplicialUndercategoryIteratedIso_postcomp,
  ``simplicialUndercategoryJoinRightRestrict_commSq,
  ``exists_edge_lift_of_trivialKanFibrations]

-- HomotopyLimitRestriction
example : List Lean.Name := [
  ``IsHomotopyLimit,
  ``isHomotopyLimit_limitMap_iff_of_lowerRetraction]
-- FiberwiseLocalization
example : List Lean.Name := [
  ``IsCartesianFibration.isLocalizationMorphism_of_strictFiber,
  ``IsCartesianFibration.isReflectiveSubcategory_of_strictFiber]

-- AdjointCompactObjects
example : List Lean.Name := [
  ``HasSmallKappaFilteredColimits,
  ``IsSmallKappaContinuous,
  ``compactTestCone,
  ``IsKappaCompactObject,
  ``IsQuasicategoryLeftAdjoint.isKappaCompactObject_image]

-- Raw coherent boundary homotopy
example : List Lean.Name := [
  ``CoherentBoundaryHomotopy.nerve_relativeLeftHomotopy_of_endpoint_raw,
  ``CoherentBoundaryHomotopy.nerve_relativeLeftHomotopy_iff_endpoint_raw]

-- IdempotentCompletion
example : List Lean.Name :=
  [ ``HigherToposTheory.IsIdempotentCompletion,
    ``HigherToposTheory.idempotentCompletion,
    ``HigherToposTheory.printedYonedaToIdempotentCompletion,
    ``HigherToposTheory.printedYonedaToIdempotentCompletion_ι,
    ``HigherToposTheory.printedYonedaToIdempotentCompletion_isIdempotentCompletion,
    ``HigherToposTheory.exists_idempotentCompletion]


-- CofinalLinearOrderGluing
open HigherToposTheory.CofinalLinearOrderGluing in
example : List Lean.Name := [
  ``intoBase, ``intoTop, ``baseInclusion, ``topInclusion, ``glued, ``comparison,
  ``inl_comparison, ``inr_comparison, ``unionIso, ``unionIso_hom_ι, ``mem_range_comparison_iff,
  ``innerAnodyne_comparison, ``isCategoricalEquivalence_comparison]


-- OrthogonalityAdjunction
example : List Lean.Name :=
  [ ``QuasicategoryAdjunction.isOrthogonal_iff
  , ``IsQuasicategoryLeftAdjoint.isOrthogonal_iff
  , ``isOrthogonal_iff_of_categoricalEquivalence
  , ``orthogonalitySourceSliceMap_projection
  , ``orthogonalitySourceSliceMap_vertex
  , ``isIso_orthogonalityFiberMap_sourceCoordinate
  , ``orthogonalityFiberMap_target
  , ``orthogonalityLiftingSpaceIso_hom_fst
  , ``orthogonalityLiftingSpace_contractible_iff
  ]

-- MarkedStraighteningAnodyne
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.markedAnodyne_relativeFinalVertexMarkedPrismInclusion,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.projectiveFibrations,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.projectiveTrivialCofibrations,
    ``HigherToposTheory.coherentMarkedStraightening_map_projectiveTrivialCofibration,
    ``HigherToposTheory.identityStraighteningProjectiveLift_kan_exact]

-- DuggerPresheafPresentation
example : List Lean.Name :=
  [ ``HigherToposTheory.WeakExponentialLimit.cofReplacement
  , ``HigherToposTheory.WeakExponentialLimit.cofProjection
  , ``HigherToposTheory.WeakExponentialLimit.presentationEquivalences
  , ``HigherToposTheory.WeakExponentialLimit.HomotopicallySurjective
  , ``HigherToposTheory.WeakExponentialLimit.exists_localizedQuillenEquivalence
  , ``HigherToposTheory.WeakExponentialLimit.exists_simplicialLocalizedQuillenEquivalence
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.adjunction
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.isQuillenAdjunction_iff_frames
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.frameTests_of_resolutions
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.projectivePresheafTensorCotensor_isModelCompatible
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.projectivePresheaf_isSimplicialModelCategory
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.exists_homotopyDensePresentation
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.exists_duggerPresentation
  , ``HigherToposTheory.WeakExponentialLimit.Dugger.exists_unconditionalDuggerPresentation
  ]
-- CombinatorialModelCategory (Corollary A.2.6.11)
example : List Lean.Name :=
  [``IsCombinatorialModelCategory.of_isAccessibleSubcategory_weakEquivalences,
    ``isCombinatorialModelCategory_iff_isAccessibleSubcategory_weakEquivalences,
    ``exists_generatingTrivialCofibrations_iff_isAccessibleSubcategory_weakEquivalences]
-- PresheafEquivalenceCriterion (HTT Corollary 5.1.6.11)
example : List Lean.Name :=
  [``HigherToposTheory.IsCompletelyCompact.of_categoricalEquivalence,
    ``HigherToposTheory.isCompletelyCompact_ambientYoneda,
    ``HigherToposTheory.MapGeneratesUnderSmallColimits.comp_of_categoricalEquivalence,
    ``HigherToposTheory.isCategoricalEquivalence_presheafFunctor_iff,
    ``HigherToposTheory.categoricalEquivalences_presheafFunctor_iff,
    ``HigherToposTheory.isCategoricalEquivalence_printedPresheafFunctor_iff,
    ``HigherToposTheory.categoricalEquivalences_printedPresheafFunctor_iff]

-- PresheafOvercategoryEquivalence (HTT Corollary 5.1.6.12)
example : List Lean.Name :=
  [``HigherToposTheory.uliftSimplicialOvercategoryIso,
    ``HigherToposTheory.uliftSimplicialOvercategoryIso_projection,
    ``HigherToposTheory.isFullyFaithful_simplicialOvercategoryPostcomp,
    ``HigherToposTheory.exists_iso_simplicialOvercategoryPostcomp_of_projection_mem_range,
    ``HigherToposTheory.admitsSmallColimits_simplicialOvercategory,
    ``HigherToposTheory.printedYonedaDiagram,
    ``HigherToposTheory.printedYonedaOvercategoryMap,
    ``HigherToposTheory.printedYonedaOvercategoryMap_projection,
    ``HigherToposTheory.isFullyFaithful_printedYonedaOvercategoryMap,
    ``HigherToposTheory.isCompletelyCompact_printedYonedaOvercategoryMap,
    ``HigherToposTheory.generatesUnderSmallColimits_printedYonedaOvercategoryMap,
    ``HigherToposTheory.exists_presheafOvercategoryFunctor,
    ``HigherToposTheory.areHomotopic_presheafOvercategoryFunctor,
    ``HigherToposTheory.isCategoricalEquivalence_presheafOvercategoryFunctor,
    ``HigherToposTheory.categoricalEquivalences_presheafOvercategoryFunctor]
-- CompactArrowObjects
example : List Lean.Name :=
  [``HigherToposTheory.hasSmallKappaFilteredColimits_functorSimplicialSet,
    ``HigherToposTheory.isSmallKappaContinuous_evalAtVertex,
    ``HigherToposTheory.arrowEndpoint_eq_evalAtVertex,
    ``HigherToposTheory.isSmallKappaContinuous_arrowEndpoint,
    ``HigherToposTheory.IsKappaCompactLeftFibration.of_isCovariantHomotopyCartesian,
    ``HigherToposTheory.IsKappaCompactLeftFibration.of_isPullback,
    ``HigherToposTheory.isKappaCompactObject_arrow_of_endpoints,
    ``HigherToposTheory.isKappaCompactObject_functorSimplicialSet_stdSimplexOne]
-- StraighteningQuillenEquivalence (HTT Theorem 2.2.1.2)
example : List Lean.Name :=
  [``HigherToposTheory.SimplicialDiagramCategory,
    ``HigherToposTheory.exists_simplicialDiagramProjectiveModel,
    ``HigherToposTheory.simplicialPresheafDiagramEquiv,
    ``HigherToposTheory.covariantDiagramEquiv,
    ``HigherToposTheory.SimplicialPresheafDiagram.exists_projectiveModelCategory,
    ``HigherToposTheory.SimplicialPresheafDiagram.isFibrant_iff_kanComplex,
    ``HigherToposTheory.SimplicialPresheafDiagram.isQuillenAdjunction_extendAdjunction,
    ``HigherToposTheory.SimplicialPresheafDiagram.extendAdjunction_weakEquivalenceCriterion,
    ``HigherToposTheory.SimplicialPresheafDiagram.isQuillenEquivalence_extendAdjunction,
    ``HigherToposTheory.coherentStraightening_preservesCofibrations,
    ``HigherToposTheory.coherentStraightening_identity_preservesWeakEquivalences,
    ``HigherToposTheory.isQuillenAdjunction_coherentStraightening,
    ``HigherToposTheory.coherentStraightening_identity_weakEquivalenceCriterion,
    ``HigherToposTheory.coherentStraightening_weakEquivalenceCriterion,
    ``HigherToposTheory.isQuillenEquivalence_coherentStraightening,
    ``HigherToposTheory.exists_coherentStraighteningQuillenEquivalence,
    ``HigherToposTheory.covariantStraighteningFunctor,
    ``HigherToposTheory.covariantUnstraighteningFunctor,
    ``HigherToposTheory.covariantStraighteningAdjunction,
    ``HigherToposTheory.exists_straighteningQuillenEquivalence]
-- OrdinaryToposCharacterization (HTT Proposition 6.1.0.1 and Definition 6.1.0.2)
example : List Lean.Name :=
  [ ``HigherToposTheory.IsEquivSheafCategory,
    ``HigherToposTheory.IsLeftExactPresheafLocalization,
    ``HigherToposTheory.HasUniversalOrdinarySmallColimits,
    ``HigherToposTheory.HasDisjointBinaryCoproducts,
    ``HigherToposTheory.HasEffectiveEquivalenceRelations,
    ``HigherToposTheory.SatisfiesGiraudAxioms,
    ``HigherToposTheory.isLeftExactPresheafLocalization_of_isEquivSheafCategory,
    ``HigherToposTheory.isEquivSheafCategory_of_isLeftExactPresheafLocalization,
    ``HigherToposTheory.isEquivSheafCategory_iff_isLeftExactPresheafLocalization,
    ``HigherToposTheory.isLocallyPresentable_of_isLeftExactPresheafLocalization,
    ``HigherToposTheory.hasLimitsOfSize_of_isLocallyPresentable,
    ``HigherToposTheory.balanced_of_giraud,
    ``HigherToposTheory.effectiveEpi_of_epi_of_giraud,
    ``HigherToposTheory.exists_epi_mono_factorization_of_giraud,
    ``HigherToposTheory.epi_pullback_snd_of_giraud,
    ``HigherToposTheory.isEquivSheafCategory_of_satisfiesGiraudAxioms,
    ``HigherToposTheory.ordinaryTopos_tfae,
    ``HigherToposTheory.isEquivSheafCategory_iff_satisfiesGiraudAxioms,
    ``HigherToposTheory.isLeftExactPresheafLocalization_iff_satisfiesGiraudAxioms,
    ``HigherToposTheory.IsOrdinaryTopos,
    ``HigherToposTheory.isOrdinaryTopos_iff_isEquivSheafCategory,
    ``HigherToposTheory.isOrdinaryTopos_iff_isLeftExactPresheafLocalization,
    ``HigherToposTheory.isOrdinaryTopos_iff_satisfiesGiraudAxioms,
    ``HigherToposTheory.isOrdinaryTopos_of_equivalence ]
-- ToposFibrations and FilteredToposEvaluation
example : List Lean.Name :=
  [``HigherToposTheory.IsToposFibration,
    ``HigherToposTheory.IsInfinityTopos.quasicategory,
    ``HigherToposTheory.IsInfinityTopos.admitsFiniteColimits_op,
    ``HigherToposTheory.IsInfinityTopos.of_categoricalEquivalences_target,
    ``HigherToposTheory.IsInfinityTopos.of_trivialKanFibrations,
    ``HigherToposTheory.IsInfinityTopos.of_iso,
    ``HigherToposTheory.GeometricMorphism.ofCategoricalEquivalences,
    ``HigherToposTheory.GeometricMorphism.ofCategoricalEquivalences_pushforward,
    ``HigherToposTheory.GeometricMorphism.ofTrivialKanFibrations,
    ``HigherToposTheory.GeometricMorphism.ofTrivialKanFibrations_pushforward,
    ``HigherToposTheory.GeometricMorphism.ofIso,
    ``HigherToposTheory.GeometricMorphism.ofIso_pushforward,
    ``HigherToposTheory.cartesianSectionsProperty,
    ``HigherToposTheory.cartesianSections,
    ``HigherToposTheory.cocartesianSectionsProperty,
    ``HigherToposTheory.cocartesianSections,
    ``HigherToposTheory.cartesianSectionsEvaluation,
    ``HigherToposTheory.cocartesianSectionsEvaluation,
    ``HigherToposTheory.mem_cartesianSections_vertex,
    ``HigherToposTheory.mem_cocartesianSections_vertex,
    ``HigherToposTheory.range_le_cartesianSections_iff,
    ``HigherToposTheory.cartesianSectionsRestriction,
    ``HigherToposTheory.cartesianSectionsRestriction_ι_family,
    ``HigherToposTheory.trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne,
    ``HigherToposTheory.UpperSet,
    ``HigherToposTheory.upperSetInclusion,
    ``HigherToposTheory.isCofinal_upperSetInclusion,
    ``HigherToposTheory.rightAnodyneExtensions_upperSetInclusion,
    ``HigherToposTheory.trivialKanFibrations_cartesianSectionsRestriction_upperSet,
    ``HigherToposTheory.strictFiberPullbackIso,
    ``HigherToposTheory.strictFiberPullbackIso_hom_fst,
    ``HigherToposTheory.IsToposFibration.pullback,
    ``HigherToposTheory.IsCocartesianFibration.isLimitDiagram_sectionSpace_iff,
    ``HigherToposTheory.IsCocartesianFibration.admitsFiniteColimits_op_sectionSpace,
    ``HigherToposTheory.IsCocartesianFibration.isLeftExact_strictFiberSectionEvaluation,
    ``HigherToposTheory.singletonProp,
    ``HigherToposTheory.fullSubcategorySingletonIso,
    ``HigherToposTheory.fullSubcategorySingletonIso_inv_ι,
    ``HigherToposTheory.posetEdge,
    ``HigherToposTheory.commaLinkSingletonIso,
    ``HigherToposTheory.isPointwiseRelativeLeftKanExtension_singleton_iff,
    ``HigherToposTheory.hasPointwiseExtensions_singleton,
    ``HigherToposTheory.singletonSectionSpaceIso,
    ``HigherToposTheory.exists_leftAdjoint_leastVertexEvaluation,
    ``HigherToposTheory.isLeftExact_of_cocartesianSection_leastVertexEvaluation,
    ``HigherToposTheory.exists_leftExact_leftAdjoint_leastVertexEvaluation,
    ``HigherToposTheory.exists_geometricMorphism_cartesianSectionsEvaluation_of_localization,
    ``HigherToposTheory.trivialKanFibrations_cartesianSectionsEvaluation_of_isTop,
    ``HigherToposTheory.exists_cartesianSectionsLocalization_of_isTop,
    ``HigherToposTheory.exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop]
-- UniversalColimitsClassification (HTT Proposition 6.1.1.4)
example : List Lean.Name :=
  [``HigherToposTheory.isCartesianFibration_ambientUniversalProjection,
    ``HigherToposTheory.categoricalEquivalences_ambientUniversalFiberComparison,
    ``HigherToposTheory.ambientUniversalEdgePullback_areHomotopic,
    ``HigherToposTheory.IsPresentableQuasicategory.simplicialOvercategory,
    ``HigherToposTheory.IsPresentableQuasicategory.fixedTargetArrowFiber,
    ``HigherToposTheory.ClassifiesCartesianFibration,
    ``HigherToposTheory.prLOp,
    ``HigherToposTheory.largePrLOp,
    ``HigherToposTheory.FactorsThroughPrLOp,
    ``HigherToposTheory.ClassifiesCartesianFibration.factorsThroughPrLOp_iff,
    ``HigherToposTheory.presentable_and_universalColimits_iff_fiberwise,
    ``HigherToposTheory.presentable_and_universalColimits_iff_factorsThroughPrLOp,
    ``HigherToposTheory.presentable_and_universalColimits_of_exists_classifying_prLOp,
    ``HigherToposTheory.presentable_and_universalColimits_iff_exists_classifying_prLOp,
    ``HigherToposTheory.presentable_and_universalColimits_iff_exists_classifying_largePrLOp]
-- UniversalColimitsUnconditional (HTT Proposition 6.1.1.4 unconditional)
example : List Lean.Name :=
  [``HigherToposTheory.exists_classifiesCartesianFibration,
    ``HigherToposTheory.exists_classifiesCartesianFibration_arrowTarget,
    ``HigherToposTheory.presentable_and_universalColimits_iff_classified_by_prLOp,
    ``HigherToposTheory.presentable_and_universalColimits_iff_classified_by_largePrLOp]
-- PresheafColimitAdjunction
example : List Lean.Name :=
  [``HigherToposTheory.printedYonedaNaturality,
    ``HigherToposTheory.areHomotopic_printedYonedaEmbedding_of_isFullyFaithful,
    ``HigherToposTheory.IsLocallySmallYonedaEmbedding,
    ``HigherToposTheory.locallySmallYonedaEmbedding,
    ``HigherToposTheory.isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding,
    ``HigherToposTheory.exists_presheafRestriction_leftAdjoint,
    ``HigherToposTheory.isQuasicategoryLeftAdjoint_presheafPushforward,
    ``HigherToposTheory.isLimitDiagram_printedYonedaPresheaf,
    ``HigherToposTheory.AdjunctionUnitTransformation.whiskeredLeftExtension,
    ``HigherToposTheory.isQuasicategoryLeftAdjoint_presheafColimitFunctor,
    ``HigherToposTheory.isLeftKan_presheafColimitAdjunction_unit,
    ``HigherToposTheory.presheafColimitAdjunction,
    ``HigherToposTheory.presheafColimitAdjunction_locallySmallYonedaEmbedding]
-- MarkedSimplexStraightening (HTT Corollary 3.2.1.16, Lemmas 3.2.3.2–3.2.3.3, Proposition 3.2.3.4)
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSimplicialPresheafDiagram.evaluateAt,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.IsProjectivelyFibrant,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.objectwiseCartesianEquivalences,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.exists_projectiveModelCategory,
    ``HigherToposTheory.coherentMarkedUnstraighteningFiberIso,
    ``HigherToposTheory.markedStraighteningFiberComparison,
    ``HigherToposTheory.markedStraighteningFiberComparison_naturality,
    ``HigherToposTheory.markedPointStraighteningAdjunction_symm_fiberMap,
    ``HigherToposTheory.rlp_markedAnodyne_coherentMarkedUnstraightening,
    ``HigherToposTheory.isObjectwiseCartesianEquivalence_of_unstraightening,
    ``HigherToposTheory.coherentMarkedStraightening_map_objectwiseCartesianEquivalence,
    ``HigherToposTheory.isQuillenAdjunction_coherentMarkedStraightening,
    ``HigherToposTheory.isPushout_markedCartesianMappingSimplex_lastCoface,
    ``HigherToposTheory.markedStraighteningPushforwardMap,
    ``HigherToposTheory.markedStraighteningPushforwardMap_vertex_cartesianEquivalence,
    ``HigherToposTheory.retraction_face_straightening_cartesianEquivalence,
    ``HigherToposTheory.markedStraighteningFiberComparison_mappingSimplex_cartesianEquivalence,
    ``HigherToposTheory.isQuillenEquivalence_markedSimplexStraightening,
    ``HigherToposTheory.exists_quillenEquivalence_markedSimplexStraightening]
-- CompactSubobjectStability (HTT Lemma 6.4.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.IsPresentableQuasicategoryAtSuccessor,
    ``HigherToposTheory.IsKappaCompactObject.of_isColimitDiagram,
    ``HigherToposTheory.IsKappaCompactObject.of_isColimitDiagram_smallCardinal,
    ``HigherToposTheory.small_subobjectIsoClasses,
    ``HigherToposTheory.IsKappaAccessibleQuasicategory.exists_compact_rank,
    ``HigherToposTheory.exists_retract_of_smallSubdiagramColimit,
    ``HigherToposTheory.isCofinal_toSlicePullback_of_filteredColimit,
    ``HigherToposTheory.locallySmall_of_isKappaAccessible,
    ``HigherToposTheory.IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound,
    ``HigherToposTheory.isKappaCompactObject_iff_essentiallyCardinalSmallSpace,
    ``HigherToposTheory.IsKappaCompactObject.of_isLimitDiagram_kappaSmall,
    ``HigherToposTheory.IsKappaCompactObject.of_isLimitDiagram_finite,
    ``HigherToposTheory.IsKappaCompactObject.of_monomorphism,
    ``HigherToposTheory.exists_regularCardinal_accessible_stable_subobjects_finiteLimits,
    ``HigherToposTheory.exists_regularCardinal_accessible_stable_subobjects_finiteLimits_of_hasUniversalColimits]
-- BifibrationFiberwiseEquivalence (HTT Proposition 2.4.7.6)
example : List Lean.Name :=
  [``HigherToposTheory.IsBifibration.kanComplex_vertexFiber,
    ``HigherToposTheory.categoricalEquivalence_of_leftFibration_vertexFibers,
    ``HigherToposTheory.categoricalEquivalence_of_bifibration_vertexFibers_of_quasicategory,
    ``HigherToposTheory.categoricalEquivalence_of_bifibration_vertexFibers_of_categoricalEquivalence,
    ``HigherToposTheory.categoricalEquivalence_of_bifibration_vertexFibers,
    ``HigherToposTheory.categoricalEquivalence_of_bifibration_vertexFibers_of_weakHomotopyEquivalence,
    ``HigherToposTheory.categoricalEquivalence_of_bifibration_vertexFibers_of_vertex,
    ``HigherToposTheory.categoricalEquivalence_baseChangeMap_of_bifibration_vertexFibers]
-- RightAnodynePushoutGluing
example : List Lean.Name :=
  [``HigherToposTheory.isCofinal_of_isPushout_of_isCofinal,
    ``HigherToposTheory.isCofinal_of_isPushout_of_isRightAnodyne,
    ``HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_mono,
    ``HigherToposTheory.isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_mono,
    ``HigherToposTheory.exists_isPushout_isRightAnodyne_not_isRightAnodyne,
    ``HigherToposTheory.mono_of_isPushout_of_isPullback,
    ``HigherToposTheory.isRightAnodyne_of_isPushout_of_isRightAnodyne_of_isPullback,
    ``HigherToposTheory.isLeftAnodyne_of_isPushout_of_isLeftAnodyne_of_isPullback,
    ``HigherToposTheory.isLeftCofinal_of_isPushout_of_isLeftCofinal,
    ``HigherToposTheory.isLeftCofinal_of_isPushout_of_isLeftAnodyne,
    ``HigherToposTheory.contravariantHEquivalences_of_isPushout_of_isRightAnodyne,
    ``HigherToposTheory.contravariantHEquivalences_of_isPushout_of_isRightAnodyne_over,
    ``HigherToposTheory.contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_mono,
    ``HigherToposTheory.contravariantTrivialCofibration_of_isPushout_of_isRightAnodyne_of_isPullback,
    ``HigherToposTheory.exists_isPushout_mono_allLegs_isRightAnodyne_not_isRightAnodyne]
-- UnmarkedCartesianEquivalence (HTT Proposition 3.1.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.cartesianEquivalence_tfae,
    ``HigherToposTheory.MarkedSSet.exists_strongInverse_of_vertexFibers,
    ``HigherToposTheory.CartesianFiberwiseCounterexample.exists_fiberwiseIso_not_preservesCartesian,
    ``HigherToposTheory.isCartesianEdge_comp_of_coherentInverse,
    ``HigherToposTheory.MarkedSSet.exists_coherentCylinder_of_stronglyHomotopic,
    ``HigherToposTheory.MarkedSSet.stronglyHomotopic_flatOver_iff_coherentCylinder,
    ``HigherToposTheory.MarkedSSet.unmarkedCartesianEquivalence_tfae,
    ``HigherToposTheory.MarkedSSet.cartesianEquivalence_tfae_of_kanBase,
    ``HigherToposTheory.MarkedSSet.cartesianEquivalence_tfae_of_isRightFibration,
    ``HigherToposTheory.MarkedSSet.exists_fiberwiseEquiv_not_unmarkedStrongInverse]
-- CompactObjectsInTowers (HTT Lemma 5.3.4.12)
example : List Lean.Name :=
  [``HigherToposTheory.isKappaCompactLeftFibration_limit_of_tower,
    ``HigherToposTheory.isKappaCompactObject_limit_categoricalFibrationTower,
    ``HigherToposTheory.hasSmallKappaFilteredColimits_and_isKappaCompactObject_limit_categoricalFibrationTower]
-- MarkedRelativeNerveUnstraightening
example : List Lean.Name :=
  [``HigherToposTheory.RelativeNerve.mem_markedRelativeNerve_op_iff_coherentMarkedUnstraightening,
    ``HigherToposTheory.RelativeNerve.markedRelativeNerveToCoherentUnstraightening,
    ``HigherToposTheory.RelativeNerve.markedRelativeNerveToCoherentUnstraightening_left_hom,
    ``HigherToposTheory.RelativeNerve.markedRelativeNerveToCoherentUnstraighteningNat,
    ``HigherToposTheory.RelativeNerve.markedRelativeNerveStraighteningComparison,
    ``HigherToposTheory.RelativeNerve.markedRelativeNerveToCoherentUnstraightening_eq_mate,
    ``HigherToposTheory.RelativeNerve.isCategoricalEquivalence_projectionMate_of_quasicategory,
    ``HigherToposTheory.RelativeNerve.rlp_markedAnodyne_coherentMarkedUnstraightening_ordinaryOpposite,
    ``HigherToposTheory.RelativeNerve.isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening,
    ``HigherToposTheory.RelativeNerve.isCartesianEquivalence_markedRelativeNerveToCoherentUnstraightening_of_isFibrant,
    ``HigherToposTheory.RelativeNerve.isCategoricalEquivalence_markedRelativeNerveToCoherentUnstraightening]
-- SmallColimitDescentCoproducts
example : List Lean.Name :=
  [``IsInfinityTopos.isLimitDiagram_coproductLeg,
    ``SmallColimitDescent.isCartesianTransformation_discrete,
    ``CartesianEdgeColimits.mixedEdge_source,
    ``CartesianEdgeColimits.mixedEdge_target]

-- InfinityToposDescentMoving
example : List Lean.Name :=
  [ ``IsInfinityTopos.universalColimits_and_cartesianArrowPushouts
  , ``IsInfinityTopos.hasSmallUniversalColimits_anyUniverse
  , ``IsInfinityTopos.hasCartesianArrowPushouts
  , ``IsInfinityTopos.isCartesianTransformation_of_pushoutSquare
  , ``IsQuasicategoryLeftAdjoint.hasCartesianArrowPushouts_of_leftExact
  , ``functorSpaces_hasCartesianArrowPushouts
  , ``isPushoutSquare_arrow_iff
  , ``isCartesianTransformation_edge_iff
  , ``arrowSquareHorizontal_eq
  , ``arrowSquareVertical_eq
  , ``HasCartesianArrowPushouts
  , ``arrowSquareHorizontal
  , ``arrowSquareVertical
  , ``presheaves_admitsSmallColimits
  , ``presheaves_hasSmallUniversalColimits
  , ``presheaves_hasCartesianArrowPushouts
  ]
-- HomotopyPullbackColimits (HTT Lemmas 5.4.5.4 & 5.4.5.5)
example : List Lean.Name :=
  [``HigherToposTheory.simplicialUndercategoryPostcompTo,
    ``HigherToposTheory.IsJoyalHomotopyCartesian.undercategory,
    ``HigherToposTheory.IsJoyalHomotopyCartesian.colimits,
    ``HigherToposTheory.IsJoyalHomotopyCartesian.op,
    ``HigherToposTheory.IsJoyalHomotopyCartesian.limits]

-- SmallLimitReduction & LTopSubcategory
example : List Lean.Name :=
  [``HigherToposTheory.PreservesFiniteLimits,
    ``HigherToposTheory.AdmitsPullbacks,
    ``HigherToposTheory.PreservesPullbacks,
    ``HigherToposTheory.AdmitsSmallProducts,
    ``HigherToposTheory.PreservesSmallProducts,
    ``HigherToposTheory.AdmitsSmallLimitsOfSize,
    ``HigherToposTheory.PreservesSmallLimitsOfSize,
    ``HigherToposTheory.admitsSmallLimitsOfSize_of_admitsPullbacks_and_products,
    ``HigherToposTheory.preservesSmallLimitsOfSize_of_preservesPullbacks_and_products,
    ``HigherToposTheory.IsVertexEdgeDetermined,
    ``HigherToposTheory.isLimitDiagram_of_subcomplex_edgeDetection,
    ``HigherToposTheory.IsLTopMorphism,
    ``HigherToposTheory.LTop,
    ``HigherToposTheory.quasicategory_LTop,
    ``HigherToposTheory.mem_LTop_vertex_iff,
    ``HigherToposTheory.mem_LTop_edge_iff,
    ``HigherToposTheory.isLimitDiagram_LTop_of_detection]

-- CatInfinityStrictLimits & LTopProducts (HTT Proposition 6.3.2.1)
example : List Lean.Name :=
  [``HigherToposTheory.isLimitDiagram_strictCoherentCone_of_strictKanCone,
    ``HigherToposTheory.largeCatInfinityProductCone,
    ``HigherToposTheory.isLimitDiagram_largeCatInfinityProductCone,
    ``HigherToposTheory.admitsSmallProducts_largeCatInfinity,
    ``HigherToposTheory.isLTopMorphism_pi_proj,
    ``HigherToposTheory.isLTopMorphism_into_pi_iff,
    ``HigherToposTheory.exists_preserved_smallProduct_LTop,
    ``HigherToposTheory.exists_isLimitDiagram_LTop_productCone,
    ``HigherToposTheory.admitsSmallProducts_LTop,
    ``HigherToposTheory.preservesSmallProducts_LTop_ι]

-- HTT 6.3.2.1, last sentence: `∏ C i` with its projections is the product in `LTop`.
example {ι : Type} (C : ULift.{1} ι → HigherToposTheory.SmallQuasicategory.{1})
    (hC : ∀ i, HigherToposTheory.IsInfinityTopos.{0, 1} (C i).1) :
    ∃ q : HigherToposTheory.simplicialLeftCone
        (CategoryTheory.nerve (CategoryTheory.Discrete (ULift.{2} (ULift.{1} ι)))) ⟶
        HigherToposTheory.LTop.{0},
      q ≫ HigherToposTheory.LTop.{0}.ι = HigherToposTheory.largeCatInfinityProductCone C ∧
        HigherToposTheory.IsLimitDiagram q :=
  HigherToposTheory.exists_isLimitDiagram_LTop_productCone C hC

-- LTopLimits (Cat̂∞ pullbacks, HTT 6.3.2.2 preservation/detection, conditional 6.3.2.3)
example : List Lean.Name :=
  [``HigherToposTheory.largeCatInfinityPullbackCone,
    ``HigherToposTheory.isLimitDiagram_largeCatInfinityPullbackCone,
    ``HigherToposTheory.admitsPullbacks_largeCatInfinity,
    ``HigherToposTheory.admitsSmallLimitsOfSize_of_isInfinityTopos,
    ``HigherToposTheory.admitsSmallColimitsOfSize_of_isInfinityTopos,
    ``HigherToposTheory.isLTopMorphism_of_categoricalEquivalence,
    ``HigherToposTheory.isInfinityTopos_of_categoricalEquivalence,
    ``HigherToposTheory.isLTopMorphism_of_joyalHomotopyCartesian_iff,
    ``HigherToposTheory.isLTopMorphism_of_joyalHomotopyCartesian_legs,
    ``HigherToposTheory.isLTopMorphism_into_pullback_iff,
    ``HigherToposTheory.isLTopMorphism_pullback_legs,
    ``HigherToposTheory.PullbackToposHypothesis,
    ``HigherToposTheory.exists_preserved_pullback_LTop_of_pullbackTopos,
    ``HigherToposTheory.admitsPullbacks_LTop_of_pullbackTopos,
    ``HigherToposTheory.preservesPullbacks_LTop_ι_of_pullbackTopos,
    ``HigherToposTheory.admitsSmallLimitsOfSize_LTop_of_pullbackTopos,
    ``HigherToposTheory.preservesSmallLimitsOfSize_LTop_ι_of_pullbackTopos]

-- IndKanExtension (HTT Lemma 5.3.5.8)
example : List Lean.Name :=
  [ ``HigherToposTheory.isKappaFiltered_printedYonedaDensityIndex_iff_indKanExtension
  , ``HigherToposTheory.isIndObject_printedYonedaVertex_indKanExtension
  , ``HigherToposTheory.indYonedaEmbedding
  , ``HigherToposTheory.indYonedaEmbedding_ι
  , ``HigherToposTheory.indYonedaEmbedding_isFullyFaithful
  , ``HigherToposTheory.indYonedaEssentialImageVertices
  , ``HigherToposTheory.indYonedaEssentialImage
  , ``HigherToposTheory.indYonedaRepresentativeVertices
  , ``HigherToposTheory.indYonedaRepresentables
  , ``HigherToposTheory.toIndYonedaEssentialImage
  , ``HigherToposTheory.toIndYonedaEssentialImage_ι
  , ``HigherToposTheory.categoricalEquivalences_toIndYonedaEssentialImage
  , ``HigherToposTheory.hasSmallKappaFilteredColimits_indObjects_indKanExtension
  , ``HigherToposTheory.isSmallKappaContinuous_indObjects_ι
  , ``HigherToposTheory.isPointwiseLeftKan_indYonedaEssentialImage_iff_representables
  , ``HigherToposTheory.hasPointwiseExtensions_indYonedaEssentialImage
  , ``HigherToposTheory.exists_isPointwiseLeftKan_indYonedaEssentialImage
  , ``HigherToposTheory.exists_leftExtension_indYonedaEssentialImage
  , ``HigherToposTheory.isPointwiseLeftKan_indYonedaEssentialImage_of_isSmallKappaContinuous
  , ``HigherToposTheory.isSmallKappaContinuous_of_isPointwiseLeftKan_indYonedaEssentialImage
  , ``HigherToposTheory.isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous
  , ``HigherToposTheory.identityLeftExtension_indYonedaEssentialImage_isLeftKan_iff
  , ``HigherToposTheory.isPointwiseLeftKan_indYonedaRepresentables_iff_isSmallKappaContinuous
  , ``HigherToposTheory.exists_isPointwiseLeftKan_indYonedaRepresentables
  ]

-- ReedyStageExtensionEquivalence (HTT Corollary A.2.9.15)
example : List Lean.Name :=
  [``HigherToposTheory.ReedyCategory.latchingToMatching_ι_π,
    ``HigherToposTheory.ReedyCategory.enlargedStageFunctorEquivLatchingMatching,
    ``HigherToposTheory.ReedyCategory.FiltrationStage,
    ``HigherToposTheory.ReedyCategory.GoodFiltration.filtrationStage,
    ``HigherToposTheory.ReedyCategory.GoodFiltration.stageExtension,
    ``HigherToposTheory.ReedyCategory.notationLatchingIso,
    ``HigherToposTheory.ReedyCategory.notationMatchingIso,
    ``HigherToposTheory.ReedyCategory.latchingIndexToOver_final,
    ``HigherToposTheory.ReedyCategory.stageMatchingIndexToUnder_initial,
    ``HigherToposTheory.ReedyCategory.latchingIsoEnlargedOverColimit,
    ``HigherToposTheory.ReedyCategory.matchingIsoEnlargedUnderLimit,
    ``HigherToposTheory.ReedyCategory.latchingToMatching_naturality,
    ``HigherToposTheory.ReedyCategory.stageNatTransEquiv,
    ``HigherToposTheory.ReedyCategory.stageExtensionCatEquivalence,
    ``HigherToposTheory.ReedyCategory.stageExtensionCatEquivalence_functor,
    ``HigherToposTheory.ReedyCategory.GoodFiltration.stageExtensionCatEquivalence,
    ``HigherToposTheory.ReedyCategory.GoodFiltration.stageExtensionEquiv,
    ``HigherToposTheory.ReedyCategory.stageRelativeLatchingMap_inl,
    ``HigherToposTheory.ReedyCategory.stageRelativeMatchingMap_fst,
    ``HigherToposTheory.ReedyCategory.stageLiftSquare,
    ``HigherToposTheory.ReedyCategory.stageLiftEquiv,
    ``HigherToposTheory.ReedyCategory.stageFactorizationMap_inl_fst,
    ``HigherToposTheory.ReedyCategory.stageFactorizationEquiv,
    ``HigherToposTheory.ReedyCategory.endo_eq_id_iff_factors_through_earlier,
    ``HigherToposTheory.ReedyCategory.bijective_enlargedStageExtraction_iff_endo_eq_id,
    ``HigherToposTheory.ReedyCategory.GoodFiltration.bijective_enlargedStageExtraction_iff_endo_eq_id]

-- ContravariantFibrantObjects
example : List Lean.Name :=
  [ ``HigherToposTheory.fibrations_eq_contravariantHFibrations,
    ``HigherToposTheory.contravariantHFibrations_terminal_iff_rightFibrations,
    ``HigherToposTheory.contravariantHFibrations_terminal_iff_isRightFibration,
    ``HigherToposTheory.isFibrant_iff_isRightFibration,
    ``HigherToposTheory.isFibrant_iff_rightFibrations,
    ``HigherToposTheory.isRightFibration_iff_isFibrant_overMk,
    ``HigherToposTheory.rightFibrations_iff_isFibrant_overMk ]

-- SectionHomotopies
example : List Lean.Name :=
  [``isLeftAnodyne_of_section_fixedHomotopy,
    ``isRightAnodyne_of_section_fixedHomotopy,
    ``exists_fiberwiseHomotopy_section_not_leftAnodyne,
    ``exists_fiberwiseHomotopy_section_not_rightAnodyne]

-- LocalMorphismClasses (HTT Definition 6.1.3.8)
example : List Lean.Name :=
  [``HigherToposTheory.LocalMorphismClasses.equivalenceArrows,
    ``HigherToposTheory.LocalMorphismClasses.IsColimitDescentArrowClass,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass,
    ``HigherToposTheory.LocalMorphismClasses.IsArrowClassCartesianConeColimit,
    ``HigherToposTheory.LocalMorphismClasses.IsStableUnderSmallCoproducts,
    ``HigherToposTheory.LocalMorphismClasses.IsStableUnderCartesianArrowPushouts,
    ``HigherToposTheory.LocalMorphismClasses.IsCoproductAndPushoutDescentArrowClass,
    ``HigherToposTheory.LocalMorphismClasses.isLocalMorphismClass_iff_arrowClassCartesianConeColimit,
    ``HigherToposTheory.LocalMorphismClasses.isLocalMorphismClass_iff_coproductAndPushoutDescent,
    ``HigherToposTheory.LocalMorphismClasses.isLocalMorphismClass_equivalenceArrows,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.mem_iff_of_homotopyCategory_iso,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.sInter,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.iInter,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.inter,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.preimage_of_descent,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.preimage_of_isLeftExact,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.preimage_of_isInverseImageFunctor,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.preimage_geometricMorphism,
    ``HigherToposTheory.LocalMorphismClasses.IsLocalMorphismClass.preimage_of_reflectsPullbacks,
    ``HigherToposTheory.LocalMorphismClasses.isLocalMorphismClass_univ_spaces]
-- ElementaryToposCartesianClosed (HTT Remark 6.1.3.11)
example : List Lean.Name :=
  [``HigherToposTheory.ElementaryToposCartesianClosed.IsLocallyCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsProductWithFunctor,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsExponentiable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_iff_exists_arrowPullback,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_iff_slicePullback,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_iff_exists_slicePullback,
    ``HigherToposTheory.ElementaryToposCartesianClosed.exists_isProductWithFunctor,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsProductWithFunctor.areHomotopic,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsExponentiable.exists_rightAdjoint,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsLocallyCartesianClosed.hasUniversalColimits,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsLocallyCartesianClosed.hasSmallUniversalColimits,
    ``HigherToposTheory.ElementaryToposCartesianClosed.hasRightAdjoint_slicePullback_to_isFinal_iff_isExponentiable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.IsLocallyCartesianClosed.isCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_of_isInfinityTopos,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianClosed_of_isInfinityTopos,
    ``HigherToposTheory.ElementaryToposCartesianClosed.spaces_isLocallyCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.spaces_isCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.admitsSmallLimits_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.exists_isFinal_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.exists_rightAdjoint_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.hasSmallUniversalColimits_iff_isLocallyCartesianClosed_of_isPresentable,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianClosed_of_isPresentable_hasSmallUniversalColimits,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_nerve_of_isFibered,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isFinal_nerve_of_isTerminal,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isProductWithFunctor_nerve_of_adjunction,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianClosed_nerve_of_adjunctions,
    ``HigherToposTheory.ElementaryToposCartesianClosed.exists_ordinary_rightAdjoint_overPullback_of_isLocallyCartesianClosed,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_nerve_of_adjunctions,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianFibration_arrowTarget_nerve_completeLattice,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isFinal_top_nerve_completeLattice,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isCartesianClosed_nerve_iff_isLocale,
    ``HigherToposTheory.ElementaryToposCartesianClosed.isLocallyCartesianClosed_nerve_iff_isLocale]
-- CartesianClassifierUniqueness (HTT Remark 3.3.2.3)
example : List Lean.Name :=
  [``HigherToposTheory.areHomotopic_iff_pullbacks_equivalent,
    ``HigherToposTheory.areHomotopic_of_pullbacks_equivalent,
    ``HigherToposTheory.isCartesianFibration_ambientPullback,
    ``HigherToposTheory.ClassifiesCartesianFibration.areHomotopic,
    ``HigherToposTheory.ClassifiesCartesianFibration.of_areHomotopic,
    ``HigherToposTheory.ambientOppositeCatInfinityKappa,
    ``HigherToposTheory.IsEssentiallyKappaSmallQuasicategory,
    ``HigherToposTheory.exists_classifiesCartesianFibration_kappa_iff,
    ``HigherToposTheory.ClassifiesCartesianFibration.areHomotopic_kappa,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration,
    ``HigherToposTheory.classifiesCartesianFibration_iff,
    ``HigherToposTheory.exists_classifiesLargeCartesianFibration_iff,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.areHomotopic,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.of_areHomotopic,
    ``HigherToposTheory.ClassifiesLargeCartesianFibration.exists_fiber_equivalence,
    ``HigherToposTheory.isEssentiallySmallQuasicategory_iff_exists_ulift,
    ``HigherToposTheory.IsUniversalCartesianFibration,
    ``HigherToposTheory.isUniversalCartesianFibration_ambient,
    ``HigherToposTheory.IsUniversalCartesianFibration.exists_equivalence,
    ``HigherToposTheory.CartesianFibrationsEquivalent.pullback_snd,
    ``HigherToposTheory.CartesianFibrationsEquivalent.pullback_of_areHomotopic,
    ``HigherToposTheory.areHomotopic_nerve_of_enrichedTransformation,
    ``HigherToposTheory.exists_nerve_lift,
    ``HigherToposTheory.areHomotopic_of_comp_nerve,
    ``HigherToposTheory.exists_areHomotopic_of_vertices,
    ``HigherToposTheory.exists_common_diagram,
    ``HigherToposTheory.exists_unstraightening_fiber_equivalence]
-- HTT 3.3.3.1
example : List Lean.Name :=
  [``cartesianClassifierPullback_rlp,
    ``rightFibrationPointwiseEquivalence_classifierCoefficientMap,
    ``cartesianClassifierCoefficientProvider,
    ``isColimitDiagram_iff_cartesianSectionRestriction,
    ``isLimitDiagram_opposite_iff_cartesianSectionPullbackRestriction]

-- HTT 3.3.3.2
example : List Lean.Name :=
  [``MarkedSSet.categoricalEquivalences_markedMapOverPostcomp,
    ``MarkedSSet.markedMapOverPointIso,
    ``cartesianFibrationClassifiedBy_cartesianClassifierPullback,
    ``cartesianClassifierPullbackRestrictionIso,
    ``exists_categoricalEquivalence_limit_cartesianSections,
    ``exists_categoricalEquivalence_limit_cartesianSections_of_catInfinity,
    ``isLimitDiagram_comp_iso_iff,
    ``isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff,
    ``MarkedSSet.markedMapOverPrecomp_comp_postcomp,
    ``MarkedSSet.markedSectionPullbackIso_naturality,
    ``MarkedSSet.markedSectionRestriction_naturality,
    ``LimitSectionCondition,
    ``coneVertexEvaluation,
    ``coneSectionRestriction,
    ``limitSectionsNatIso,
    ``limitSectionsNatIso_hom_app,
    ``limitSectionCondition_of_isLimitDiagram,
    ``cartesianFibrationClassifiedBy_of_isCartesianEquivalence,
    ``coneSectionsFunctor_obj,
    ``coneVertexSectionsFunctor_obj,
    ``restrictedSectionsFunctor_obj,
    ``coneSectionsFunctor_map,
    ``coneVertexSectionsFunctor_map,
    ``restrictedSectionsFunctor_map,
    ``coneSectionsFunctor_map_eq,
    ``coneVertexSectionsFunctor_map_eq,
    ``restrictedSectionsFunctor_map_eq,
    ``coneVertexEvaluation_app,
    ``coneSectionRestriction_app,
    ``limitValueToConeVertexSections,
    ``categoricalEquivalences_limitValueToConeVertexSections,
    ``limitConeFibration,
    ``limitValueSectionsIso,
    ``limitValueSectionsIso_hom,
    ``limitCartesianSectionsIso]
-- LeftExactInfinityCategories (HTT Definition 6.3.4.3)
example : List Lean.Name :=
  [``HigherToposTheory.LeftExactInfinityCategories.AdmitsFiniteLimits,
    ``HigherToposTheory.LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isInfinityLimit,
    ``HigherToposTheory.LeftExactInfinityCategories.admitsFiniteLimits_iff_exists_isLimitDiagram,
    ``HigherToposTheory.LeftExactInfinityCategories.admitsFiniteLimits_iff_of_categoricalEquivalences,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_id,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_comp,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_iff_of_areHomotopic,
    ``HigherToposTheory.LeftExactInfinityCategories.edgeToCoherent,
    ``HigherToposTheory.LeftExactInfinityCategories.edgeFunctor,
    ``HigherToposTheory.LeftExactInfinityCategories.simplexEdgeFunctor,
    ``HigherToposTheory.LeftExactInfinityCategories.functorEdge,
    ``HigherToposTheory.LeftExactInfinityCategories.edgeFunctor_functorEdge_eq,
    ``HigherToposTheory.LeftExactInfinityCategories.edgeFunctor_id,
    ``HigherToposTheory.LeftExactInfinityCategories.areHomotopic_edgeFunctor_of_compStruct,
    ``HigherToposTheory.LeftExactInfinityCategories.homMk_eq_iff_areHomotopic_edgeFunctor,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_edgeFunctor_iff_of_homMk_eq,
    ``HigherToposTheory.LeftExactInfinityCategories.isLeftExact_edgeFunctor_of_compStruct,
    ``HigherToposTheory.LeftExactInfinityCategories.HCatInfinityLex,
    ``HigherToposTheory.LeftExactInfinityCategories.mem_hCatInfinityLex_hom_iff_exists,
    ``HigherToposTheory.LeftExactInfinityCategories.hCatInfinityLexIncl,
    ``HigherToposTheory.LeftExactInfinityCategories.hCatInfinityLexIncl_obj_injective,
    ``HigherToposTheory.LeftExactInfinityCategories.hCatInfinityLexNerveIncl,
    ``HigherToposTheory.LeftExactInfinityCategories.innerFibration_hCatInfinityLexNerveIncl,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLex,
    ``HigherToposTheory.LeftExactInfinityCategories.mem_catInfinityLex_obj,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLexPullback,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLexNerveLift,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLex_isPullback,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLexPullbackIso,
    ``HigherToposTheory.LeftExactInfinityCategories.catInfinityLexPullbackIso_hom_fst,
    ``HigherToposTheory.LeftExactInfinityCategories.innerFibration_catInfinityLex_ι,
    ``HigherToposTheory.LeftExactInfinityCategories.quasicategory_catInfinityLex,
    ``HigherToposTheory.LeftExactInfinityCategories.mem_catInfinityLex_obj_zero,
    ``HigherToposTheory.LeftExactInfinityCategories.vertex_mem_catInfinityLex_iff,
    ``HigherToposTheory.LeftExactInfinityCategories.mem_catInfinityLex_obj_one,
    ``HigherToposTheory.LeftExactInfinityCategories.edge_mem_catInfinityLex_iff,
    ``HigherToposTheory.LeftExactInfinityCategories.edge_mem_catInfinityLex_iff_preservesFiniteLimitDiagrams,
    ``HigherToposTheory.LeftExactInfinityCategories.mem_catInfinityLex_obj_iff_vertices_and_edges,
    ``HigherToposTheory.LeftExactInfinityCategories.id_edge_mem_catInfinityLex,
    ``HigherToposTheory.LeftExactInfinityCategories.compStruct_mem_catInfinityLex,
    ``HigherToposTheory.LeftExactInfinityCategories.categoricalEquivalences_mem_catInfinityLex_iff]
-- EtaleSliceFibration (HTT Remarks 6.3.5.3 & 6.3.5.10)
example : List Lean.Name :=
  [``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.leftRightEquiv,
    ``HigherToposTheory.EtaleSliceFibration.geometricMorphismId,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.id,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.comp,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.IsEtale,
    ``HigherToposTheory.EtaleSliceFibration.IsRightGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.IsLeftGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.IsEtaleRightGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.IsEtaleLeftGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleRightGeometricMorphism_iff_factorization,
    ``HigherToposTheory.EtaleSliceFibration.isEtale_geometricMorphismId,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.isEtale_id,
    ``HigherToposTheory.EtaleSliceFibration.GeometricMorphism.isEtale_of_categoricalEquivalences_inverseImage,
    ``HigherToposTheory.EtaleSliceFibration.GeometricMorphism.isEtale_of_categoricalEquivalences_pushforward,
    ``HigherToposTheory.EtaleSliceFibration.GeometricMorphism.IsEtale.comp,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.IsEtale.comp,
    ``HigherToposTheory.EtaleSliceFibration.LeftGeometricMorphism.isEtale_comp_iff,
    ``HigherToposTheory.EtaleSliceFibration.etaleLeftGeometricSubcomplex,
    ``HigherToposTheory.EtaleSliceFibration.etaleRightGeometricSubcomplex,
    ``HigherToposTheory.EtaleSliceFibration.adjointFunctorEquivalence_of_section_restricts,
    ``HigherToposTheory.EtaleSliceFibration.exists_adjointFunctorEquivalence_restricts,
    ``HigherToposTheory.EtaleSliceFibration.etaleAdjointFunctorEquivalence_of_section,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleAdjointFunctorEquivalence,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleAdjointCoreEquivalence,
    ``HigherToposTheory.EtaleSliceFibration.HomotopyRTop,
    ``HigherToposTheory.EtaleSliceFibration.HomotopyLTop,
    ``HigherToposTheory.EtaleSliceFibration.HomotopyRTopEt,
    ``HigherToposTheory.EtaleSliceFibration.HomotopyLTopEt,
    ``HigherToposTheory.EtaleSliceFibration.homotopyRTopEtInclusion,
    ``HigherToposTheory.EtaleSliceFibration.homotopyLTopEtInclusion,
    ``HigherToposTheory.EtaleSliceFibration.homotopyRTopEquivLTopOp,
    ``HigherToposTheory.EtaleSliceFibration.homotopyRTopEtToLTopEtOp_comp_inclusion,
    ``HigherToposTheory.EtaleSliceFibration.homotopyLTopEtOpToRTopEt_comp_inclusion,
    ``HigherToposTheory.EtaleSliceFibration.homotopyRTopEtEquivLTopEtOp,
    ``HigherToposTheory.EtaleSliceFibration.targetEval,
    ``HigherToposTheory.EtaleSliceFibration.isCartesianFibration_targetEval,
    ``HigherToposTheory.EtaleSliceFibration.isCocartesianFibration_targetEval,
    ``HigherToposTheory.EtaleSliceFibration.isCartesianEdge_targetEval_iff_isPullbackSquare,
    ``HigherToposTheory.EtaleSliceFibration.categoricalEquivalences_targetEvalFiber_comparison,
    ``HigherToposTheory.EtaleSliceFibration.isInfinityTopos_targetEvalFiber,
    ``HigherToposTheory.EtaleSliceFibration.exists_leftAdjoint_slicewiseEquivalence_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleInverseImage_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.isInverseImageFunctor_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleLeftGeometricMorphism_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleGeometricMorphism_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleLeftGeometricMorphism_slicePullback,
    ``HigherToposTheory.EtaleSliceFibration.areHomotopic_slicePullback_comp_sliceInverseImage,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleGeometricMorphism_arrowPullback,
    ``HigherToposTheory.EtaleSliceFibration.areHomotopic_slicePullback_const,
    ``HigherToposTheory.EtaleSliceFibration.areHomotopic_slicePullback_comp,
    ``HigherToposTheory.EtaleSliceFibration.areHomotopic_slicePullback_of_homMk_eq,
    ``HigherToposTheory.EtaleSliceFibration.slicePullbackMorphism,
    ``HigherToposTheory.EtaleSliceFibration.slicePullbackMorphism_isEtale,
    ``HigherToposTheory.EtaleSliceFibration.sliceHomotopyFunctor,
    ``HigherToposTheory.EtaleSliceFibration.sliceHomotopyRightFunctor,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleEquivalence_sliceOverFinal,
    ``HigherToposTheory.EtaleSliceFibration.nonempty_sliceHomotopyFunctor_finalIso,
    ``HigherToposTheory.EtaleSliceFibration.areHomotopic_slicePullback_toFinal,
    ``HigherToposTheory.EtaleSliceFibration.isEtale_of_comm_over_etale,
    ``HigherToposTheory.EtaleSliceFibration.isEtale_of_comm_pushforward_over_etale,
    ``HigherToposTheory.EtaleSliceFibration.isEtaleLeftGeometricMorphism_of_comm_over_etale,
    ``HigherToposTheory.EtaleSliceFibration.exists_etaleSlice_mappingSpace_equivalence,
    ``HigherToposTheory.EtaleSliceFibration.exists_sliceEquivalence_of_isEtale,
    ``HigherToposTheory.EtaleSliceFibration.isEtale_iff_exists_sliceEquivalence]
-- ProperGeometricMorphisms (HTT Definition 7.3.1.4)
example : List Lean.Name :=
  [``HigherToposTheory.ProperGeometricMorphisms.isLeftAdjointable_of_isEquivalence_vertical,
    ``HigherToposTheory.ProperGeometricMorphisms.quasicategory_of_isInfinityTopos,
    ``HigherToposTheory.ProperGeometricMorphisms.isQuasicategoryLeftAdjoint_id_of_isInfinityTopos,
    ``HigherToposTheory.ProperGeometricMorphisms.isLeftExact_id_of_isInfinityTopos,
    ``HigherToposTheory.ProperGeometricMorphisms.identityGeometricMorphism,
    ``HigherToposTheory.ProperGeometricMorphisms.identityGeometricMorphism_pushforward,
    ``HigherToposTheory.ProperGeometricMorphisms.identityGeometricMorphism_inverseImage,
    ``HigherToposTheory.ProperGeometricMorphisms.toSmallQuasicategory,
    ``HigherToposTheory.ProperGeometricMorphisms.vertexCarrier,
    ``HigherToposTheory.ProperGeometricMorphisms.vertexCarrier_quasicategory,
    ``HigherToposTheory.ProperGeometricMorphisms.coherentEdgeOfSimplex,
    ``HigherToposTheory.ProperGeometricMorphisms.edgeFunctor,
    ``HigherToposTheory.ProperGeometricMorphisms.IsGeometricMorphismEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.rTop,
    ``HigherToposTheory.ProperGeometricMorphisms.isInfinityTopos_of_mem_rTop,
    ``HigherToposTheory.ProperGeometricMorphisms.isGeometricMorphismEdge_of_mem_rTop,
    ``HigherToposTheory.ProperGeometricMorphisms.innerFibration_rTop_ι,
    ``HigherToposTheory.ProperGeometricMorphisms.quasicategory_rTop,
    ``HigherToposTheory.ProperGeometricMorphisms.toposVertex,
    ``HigherToposTheory.ProperGeometricMorphisms.geometricMorphismEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.geometricMorphismEdge_ι,
    ``HigherToposTheory.ProperGeometricMorphisms.edgeFunctor_geometricMorphismEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.isIso_homMk_rTop_iff,
    ``HigherToposTheory.ProperGeometricMorphisms.squareUpperTriangle,
    ``HigherToposTheory.ProperGeometricMorphisms.squareLowerTriangle,
    ``HigherToposTheory.ProperGeometricMorphisms.squareDiag,
    ``HigherToposTheory.ProperGeometricMorphisms.squareCornerVertex,
    ``HigherToposTheory.ProperGeometricMorphisms.squareCorner,
    ``HigherToposTheory.ProperGeometricMorphisms.squareTopEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.squareBottomEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.squareLeftEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.squareRightEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.squareDiagEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.squareTopEdge_src,
    ``HigherToposTheory.ProperGeometricMorphisms.squareTopEdge_tgt,
    ``HigherToposTheory.ProperGeometricMorphisms.squareBottomEdge_src,
    ``HigherToposTheory.ProperGeometricMorphisms.squareBottomEdge_tgt,
    ``HigherToposTheory.ProperGeometricMorphisms.squareLeftEdge_src,
    ``HigherToposTheory.ProperGeometricMorphisms.squareLeftEdge_tgt,
    ``HigherToposTheory.ProperGeometricMorphisms.squareRightEdge_src,
    ``HigherToposTheory.ProperGeometricMorphisms.squareRightEdge_tgt,
    ``HigherToposTheory.ProperGeometricMorphisms.squareDiagEdge_src,
    ``HigherToposTheory.ProperGeometricMorphisms.squareDiagEdge_tgt,
    ``HigherToposTheory.ProperGeometricMorphisms.squareTop,
    ``HigherToposTheory.ProperGeometricMorphisms.squareBottom,
    ``HigherToposTheory.ProperGeometricMorphisms.squareLeft,
    ``HigherToposTheory.ProperGeometricMorphisms.squareRight,
    ``HigherToposTheory.ProperGeometricMorphisms.squareDiagonal,
    ``HigherToposTheory.ProperGeometricMorphisms.toposSquareIso,
    ``HigherToposTheory.ProperGeometricMorphisms.IsLeftAdjointableToposSquare,
    ``HigherToposTheory.ProperGeometricMorphisms.isLeftAdjointableToposSquare_of_isEquivalence_vertical,
    ``HigherToposTheory.ProperGeometricMorphisms.isLeftAdjointableToposSquare_of_isEquivalence_horizontal,
    ``HigherToposTheory.ProperGeometricMorphisms.isPullbackSquare_of_isEquivalence_horizontal,
    ``HigherToposTheory.ProperGeometricMorphisms.exists_toposSquare_of_areHomotopic,
    ``HigherToposTheory.ProperGeometricMorphisms.IsCartesianRectangle,
    ``HigherToposTheory.ProperGeometricMorphisms.isCartesianRectangle_iff_right_and_outer,
    ``HigherToposTheory.ProperGeometricMorphisms.rectangleRightEdge,
    ``HigherToposTheory.ProperGeometricMorphisms.IsProperGeometricMorphism,
    ``HigherToposTheory.ProperGeometricMorphisms.isCategoricalEquivalence_squareLeft_of_isPullbackSquare,
    ``HigherToposTheory.ProperGeometricMorphisms.isProperGeometricMorphism_of_equivalence,
    ``HigherToposTheory.ProperGeometricMorphisms.isProperGeometricMorphism_id,
    ``HigherToposTheory.ProperGeometricMorphisms.isProperGeometricMorphism_of_isPullbackSquare,
    ``HigherToposTheory.ProperGeometricMorphisms.isProperGeometricMorphism_iff_of_areHomotopic]
