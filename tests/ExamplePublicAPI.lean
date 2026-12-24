module

import HigherToposTheory

/-! Public declarations used by the mathematical examples. -/

open CategoryTheory HigherToposTheory SSet

-- HTT Proposition 3.1.3.7: the Cartesian model structure is combinatorial
example : List Lean.Name := [
  ``MarkedSSet.exists_leftProper_combinatorialCartesianModelCategory,
  ``MarkedSSet.isPerfectMorphismClass_cartesianEquivalences,
  ``MarkedSSet.isStableUnderFilteredColimits_cartesianEquivalences,
  ``MarkedSSet.exists_cartesianModelCategory,
  ``MarkedSSet.markedAnodyne_markedFinalVertex,
  ``MarkedSSet.isCartesianEquivalence_of_markedAnodyne]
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
  ``EnrichedFunctorCategory.exists_enrichedDiagramModelStructures,
  ``EnrichedFunctorCategory.diagramEnrichedOrdinaryCategory,
  ``EnrichedFunctorCategory.diagramTensors,
  ``EnrichedFunctorCategory.diagramCotensors,
  ``EnrichedFunctorCategory.exists_compatibleEnrichedDiagramModelStructures]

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
-- TruncatedMorphismReflection
example : List Lean.Name := [
  ``truncatedMorphismProperty,
  ``constArrowVertex,
  ``arrowEndpoint_constArrowVertex,
  ``isTruncatedMorphism_neg_two_constArrowVertex,
  ``isTruncatedMorphism_iff_isTruncatedObject_strictFiberVertex,
  ``isReflectiveSubcategory_truncatedMorphismProperty,
  ``isReflectiveSubcategory_truncatedMorphismProperty_neg_two]

-- CompactDiagramUndercategories
example : List Lean.Name := [
  ``LeanFormalizations.Quasicategories.IsKappaSmall,
  ``IsKappaCompactObject,
  ``IsKappaCompactLeftFibration,
  ``isKappaCompactObject_iff_isKappaCompactLeftFibration,
  ``isKappaCompactLeftFibration_simplicialUndercategoryProjection,
  ``isKappaCompactLeftFibration_fatUndercategoryProjection]

-- AdjointCompactObjects
example : List Lean.Name := [
  ``HasSmallKappaFilteredColimits,
  ``IsSmallKappaContinuous,
  ``compactTestCone,
  ``IsKappaCompactObject,
  ``IsQuasicategoryLeftAdjoint.isKappaCompactObject_image]

-- Compact small colimits
example : List Lean.Name := [
  ``IsColimitDiagram.isKappaCompactObject_of_vertexwise,
  ``IsColimitDiagram.isKappaCompactObject_and_lift_of_vertexwise,
  ``IsColimitDiagram.isKappaCompactObject_pushout]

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

-- RelativeSingularToposCorollary (HTT Corollary 7.1.4.4)
example : List Lean.Name :=
  [ ``HigherToposTheory.basisSheafObjects
  , ``HigherToposTheory.basisSheaves
  , ``HigherToposTheory.sheafBasisRestriction
  , ``HigherToposTheory.trivialKanFibrations_sheafBasisRestriction
  , ``HigherToposTheory.categoricalEquivalences_sheafBasisRestriction
  , ``HigherToposTheory.basisSheafExtension
  , ``HigherToposTheory.categoricalEquivalences_basisSheafExtension
  , ``HigherToposTheory.paracompactBasisSheaves
  , ``HigherToposTheory.paracompactSheafBasisRestriction
  , ``HigherToposTheory.trivialKanFibrations_paracompactSheafBasisRestriction
  , ``HigherToposTheory.paracompactBasisSheafExtension
  , ``HigherToposTheory.categoricalEquivalences_paracompactBasisSheafExtension
  , ``HigherToposTheory.IsInfinityTopos.of_categoricalEquivalence
  , ``HigherToposTheory.spacesOverBaseBifibrantNerve
  , ``HigherToposTheory.projectivePresheafBifibrantNerve
  , ``HigherToposTheory.strictPresheafNerveComparison
  , ``HigherToposTheory.singPresheafFunctor
  , ``HigherToposTheory.singBasisFunctor
  , ``HigherToposTheory.singBasisFunctor_vertex_eval
  , ``HigherToposTheory.singSheafFunctor
  , ``HigherToposTheory.singSheafFunctor_comp_restriction
  , ``HigherToposTheory.bifibrant_forgetEnrichment_iff
  , ``HigherToposTheory.relativeRealizationEnrichedFunctor
  , ``HigherToposTheory.relativeRealizationEnrichedAdjunction
  , ``HigherToposTheory.relativeDerivedAdjunction
  , ``HigherToposTheory.areHomotopic_derivedRight_comp_strictPresheafNerveComparison
  , ``HigherToposTheory.essSurj_strictPresheafNerveComparison
  , ``HigherToposTheory.IsStrictBasisSheaf
  , ``HigherToposTheory.strictBasisSheavesNerve
  , ``HigherToposTheory.RelativeSheafUnitWeakEquivalence
  , ``HigherToposTheory.relativeRealization_counit_weakEquivalence
  , ``HigherToposTheory.strictBasisSheavesComparison
  , ``HigherToposTheory.exists_derivedRightToStrictBasisSheaves
  , ``HigherToposTheory.isCategoricalEquivalence_strictBasisSheavesComparison
  , ``HigherToposTheory.isCategoricalEquivalence_singBasisFunctor
  , ``HigherToposTheory.isCategoricalEquivalence_singSheafFunctor
  , ``HigherToposTheory.isInfinityTopos_spacesOverBaseBifibrantNerve
  ]
-- ClosedSubspaceSectionExtension (HTT Corollary 7.1.5.5)
example : List Lean.Name :=
  [``HigherToposTheory.mem_paracompactOpenBasis_of_subtype,
    ``HigherToposTheory.exists_mem_paracompactOpenBasis_subset_of_isClosed,
    ``HigherToposTheory.OrderedSupportData,
    ``HigherToposTheory.OrderedSupportData.presheaf,
    ``HigherToposTheory.OrderedSupportData.ofCellularModel,
    ``HigherToposTheory.OrderedSupportData.presheafIsoOfCellularModel,
    ``HigherToposTheory.OrderedSupportData.barycentricEquiv,
    ``HigherToposTheory.sliceMappingSpace_kanComplex,
    ``HigherToposTheory.mapOverVertexEquiv,
    ``HigherToposTheory.mapOverSimplicialSetOpensIso,
    ``HigherToposTheory.SatisfiesLocallyFiniteSupport,
    ``HigherToposTheory.locallyFiniteMapSubcomplex,
    ``HigherToposTheory.locallyFiniteMapRestrict,
    ``HigherToposTheory.locallyFiniteMapVertexOfCoords,
    ``HigherToposTheory.exists_paracompactOpenBasis_lift_locallyFiniteMapVertex,
    ``HigherToposTheory.exists_edge_to_locallyFiniteMapSubcomplex,
    ``HigherToposTheory.exists_open_section_samePathComponent_mapOver,
    ``HigherToposTheory.closedPullbackOver,
    ``HigherToposTheory.mapOverSubspaceIsoPullback,
    ``HigherToposTheory.relativeSingularClosedRestrict,
    ``HigherToposTheory.relativeSingularClosedRestrict_app_apply,
    ``HigherToposTheory.closedPullbackRelativeSingularSheaf,
    ``HigherToposTheory.exists_open_section_samePathComponent_relativeSingularSheaf,
    ``HigherToposTheory.CellularClosedPullbackRepresentation,
    ``HigherToposTheory.exists_open_section_samePathComponent_of_cellularRepresentation]
-- MarkedStraighteningProducts
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSimplicialPresheafDiagram.exteriorProduct,
    ``HigherToposTheory.MarkedSimplicialPresheafDiagram.exteriorProduct_value,
    ``HigherToposTheory.intervalFlatOver,
    ``HigherToposTheory.intervalSharpOver,
    ``HigherToposTheory.coherentMarkedStraighteningProductComparison,
    ``HigherToposTheory.coherentMarkedStraighteningProductComparison_cartesianEquivalence,
    ``HigherToposTheory.markedDiagramTensor,
    ``HigherToposTheory.markedDiagramTensor_value,
    ``HigherToposTheory.markedDiagramTensorMap,
    ``HigherToposTheory.markedSSetOverProductMap,
    ``HigherToposTheory.markedStraighteningProductPointComparison,
    ``HigherToposTheory.markedStraighteningProductPointComparison_cartesianEquivalence,
    ``HigherToposTheory.markedStraighteningProductPointComparison_natural_right]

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
-- JardineLocalModelStructure
open HigherToposTheory.LocalModelStructure in
example : List Lean.Name :=
  [ ``exists_localModelStructure
  , ``exists_localModelStructure_of_pushoutStable
  , ``localEquivalencesPushoutStable
  , ``IsLocalEquivalence
  , ``localEquivalences
  , ``isLocalEquivalence_of_anodyne
  , ``kanComplex_arrowHornColim_terminal
  , ``arrowHornColim
  , ``arrowHornInfIncl
  , ``anodyne_arrowHornInfIncl
  , ``diagramSimplicialEnrichment
  , ``isPerfectMorphismClass_localEquivalences
  ]
-- Enriched cofibrations pull back projective cofibrations (HTT Proposition A.3.3.9)
example : List Lean.Name := [
  ``EnrichedModel.cofibration_pullback_projective,
  ``EnrichedModel.HasProjectiveUnit,
  ``EnrichedModel.hasProjectiveUnit_of_isIso_map,
  ``EnrichedModel.isIso_old_map,
  ``EnrichedModel.restriction_old_preserves_projectiveCofibrations,
  ``EnrichedModel.relativeCellComplex_hasProjectiveUnit,
  ``EnrichedModel.attachCells_hasProjectiveUnit,
  ``EnrichedModel.hasProjectiveUnit_of_transfiniteComposition,
  ``EnrichedModel.restriction_preserves_projectiveCofibrations_of_hasProjectiveUnit,
  ``EnrichedModel.restriction_preserves_projectiveCofibrations_of_representable,
  ``EnrichedModel.unit_projectiveCofibration_of_representableUnit]
-- SmallColimitDescentCoproducts
example : List Lean.Name :=
  [``IsInfinityTopos.isLimitDiagram_coproductLeg,
    ``SmallColimitDescent.isCartesianTransformation_discrete,
    ``CartesianEdgeColimits.mixedEdge_source,
    ``CartesianEdgeColimits.mixedEdge_target]

-- LocalClassesEffectiveEpimorphisms (HTT Proposition 6.2.3.14)
example : List Lean.Name :=
  [``IsInfinityTopos.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms,
    ``IsInfinityTopos.isLocalMorphismClass_iff_isCartesianColimitStable,
    ``IsLocalMorphismClass,
    ``IsCoproductStableArrowClass,
    ``IsCartesianPushoutStableArrowClass,
    ``IsCartesianColimitStableArrowClass,
    ``DescendsAlongEffectiveEpimorphisms]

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

-- MarkedStraighteningEquivalenceCriterion (HTT Lemma 3.2.4.1)
example : List Lean.Name := [
  ``HigherToposTheory.MarkedSSet.sharpEnrichedTensors,
  ``HigherToposTheory.MarkedSSet.sharpEnrichedCotensors,
  ``HigherToposTheory.MarkedSSet.sharpEnrichedTensors_isModelCompatible,
  ``HigherToposTheory.MarkedSimplicialPresheafDiagram.enrichedFunctorEquivalence,
  ``HigherToposTheory.MarkedSimplicialPresheafDiagram.sharpDiagramTensorHomAdjunction,
  ``HigherToposTheory.MarkedSimplicialPresheafDiagram.sharpDiagramEnrichedModelTensors,
  ``HigherToposTheory.MarkedSSet.sharpSliceTensorCotensor,
  ``HigherToposTheory.MarkedSSet.isCofibrant_markedSSetOver,
  ``HigherToposTheory.MarkedSSet.sharpSliceTensorCotensor_isModelCompatible,
  ``HigherToposTheory.MarkedSSet.sharpSliceEnrichedModelTensors,
  ``HigherToposTheory.straighteningToAmbient,
  ``HigherToposTheory.markedSharpTensorComparison,
  ``HigherToposTheory.coherentMarkedUnstraighteningEnriched,
  ``HigherToposTheory.coherentMarkedUnstraighteningEnriched_underlyingIso,
  ``HigherToposTheory.coherentMarkedStraighteningEnrichedAdjunction,
  ``HigherToposTheory.isQuillenAdjunction_enriched,
  ``HigherToposTheory.markedStraightening_quillenEquivalence_iff_bifibrantEnrichedWeakEquivalence,
  ``HigherToposTheory.markedStraightening_quillenEquivalence_iff_bifibrantSimplicialEquivalence,
  ``HigherToposTheory.markedStraightening_quillenEquivalence_iff_bifibrantNerveEquivalence]
-- SimplexUnstraighteningEquivalence (HTT Lemma 2.2.3.10)
example : List Lean.Name :=
  [``HigherToposTheory.simplexUnstraightening_isGeometricEquivalence]
-- LocalEquivalencesOnStalks (HTT Remark 6.5.2.2)
open HigherToposTheory.LocalModelStructure in
example : List Lean.Name :=
  [``isLocalEquivalence_iff_of_isConservativeFamilyOfPoints,
    ``simplicialGeometricWeakEquivalences_invertedBy_components]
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

-- ReedyModelStructure and ReedyCoendQuillenBifunctor
example : List Lean.Name :=
  [``HigherToposTheory.ReedyCategory.HasTrivialEndomorphisms,
    ``HigherToposTheory.ReedyCategory.hasTrivialEndomorphisms_toBookReedyCategory,
    ``HigherToposTheory.ReedyCategory.simplexReedyCategory_hasTrivialEndomorphisms,
    ``HigherToposTheory.ReedyCategory.relativeMatchingMap,
    ``HigherToposTheory.ReedyCategory.reedyCofibrations,
    ``HigherToposTheory.ReedyCategory.reedyFibrations,
    ``HigherToposTheory.ReedyCategory.reedyTrivialCofibrations_iff,
    ``HigherToposTheory.ReedyCategory.reedyTrivialFibrations_iff,
    ``HigherToposTheory.ReedyCategory.reedyModelCategory,
    ``HigherToposTheory.ReedyCategory.reedyModelCategoryAxioms,
    ``HigherToposTheory.ReedyCategory.exists_reedyModelCategory,
    ``HigherToposTheory.ReedyCategory.coendBifunctor,
    ``HigherToposTheory.ReedyCategory.coendBifunctorIsoCoequalizer,
    ``HigherToposTheory.ReedyCategory.pushoutProductModelAxiom_coendBifunctor,
    ``HigherToposTheory.ReedyCategory.isLeftQuillenBifunctor_coendBifunctor]

-- SmallLeftKanAdjoint, SmallSetLocalityTransfer and GroupoidObjectsLocality (locality parts of HTT Lemmas 5.5.4.17-5.5.4.19, Prop. 6.1.2.9)
example : List Lean.Name :=
  [``HigherToposTheory.SmallSetLocality.isIso_geometricPrecompose_iff_representedEdge,
    ``HigherToposTheory.SmallSetLocality.isEquivalenceEdge_representedEdge_rightAdjoint_iff,
    ``HigherToposTheory.SmallSetLocality.isLocal_rightAdjoint_iff,
    ``HigherToposTheory.SmallSetLocality.small_postcomp_image,
    ``HigherToposTheory.SmallSetLocality.isLocal_iUnion_iff,
    ``HigherToposTheory.SmallSetLocality.small_iUnion_edges,
    ``HigherToposTheory.SmallSetLocality.isStronglySaturated_representedEquivalences,
    ``HigherToposTheory.SmallSetLocality.exists_leftKanExtension_leftAdjoint_of_admitsSmallColimits,
    ``HigherToposTheory.SmallSetLocality.counitArrowFunctor,
    ``HigherToposTheory.SmallSetLocality.counitEdge,
    ``HigherToposTheory.SmallSetLocality.counitArrowFunctor_arrowEndpoint_zero,
    ``HigherToposTheory.SmallSetLocality.counitArrowFunctor_arrowEndpoint_one,
    ``HigherToposTheory.SmallSetLocality.isEquivalenceEdge_representedEdge_counit_iff_isIso_homotopyHomMap,
    ``HigherToposTheory.SmallSetLocality.isLimitDiagram_iff_forall_isIso_homotopyHomMap_const,
    ``HigherToposTheory.SmallSetLocality.HasSmallColimitGenerators,
    ``HigherToposTheory.SmallSetLocality.HasSmallColimitGenerators.of_isKappaAccessibleQuasicategory,
    ``HigherToposTheory.SmallSetLocality.constDiagramFunctor,
    ``HigherToposTheory.SmallSetLocality.constDiagramFunctor_app_zero,
    ``HigherToposTheory.SmallSetLocality.constDiagramFunctor_evalAtVertex,
    ``HigherToposTheory.SmallSetLocality.constDiagramFunctor_pre,
    ``HigherToposTheory.SmallSetLocality.exists_small_local_set_limitConeObjects,
    ``HigherToposTheory.SmallSetLocality.limitConeObjects_eq_isLocal,
    ``HigherToposTheory.SmallSetLocality.exists_small_local_set_iInf,
    ``HigherToposTheory.SmallLeftKanAdjoint.exists_pointwiseLeftKanExtension_leftAdjoint,
    ``HigherToposTheory.SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits,
    ``HigherToposTheory.exists_small_local_set_groupoidObjects,
    ``HigherToposTheory.exists_small_local_set_groupoidObjects_of_isKappaAccessible,
    ``HigherToposTheory.HasAccessibleSmallSetLocalizations,
    ``HigherToposTheory.groupoidObjects_stronglyReflective_of_smallSetLocalization]

-- ZeroToposTheorem (HTT Theorem 6.4.2.1 & Remark 6.4.2.2)
example : List Lean.Name :=
  [ ``HigherToposTheory.HasSmallColimitsOfSize
  , ``HigherToposTheory.hasSmallColimitsOfSize_iff_admitsSmallColimits
  , ``HigherToposTheory.isLocallySmallQuasicategory_of_small
  , ``HigherToposTheory.isPresentableQuasicategory_iff_exists_completeLattice
  , ``HigherToposTheory.essentiallySmall_of_isPresentableQuasicategory_zero
  , ``HigherToposTheory.isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero
  , ``HigherToposTheory.hasSmallUniversalColimits_nerve_ulift_iff_isLocale
  , ``HigherToposTheory.hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat
  , ``HigherToposTheory.exists_restricted_leftExactLocalization_truncatedObjects
  , ``HigherToposTheory.isLiteralZeroTopos_of_exists_infinityTopos
  , ``HigherToposTheory.uliftHomotopyFunctor
  , ``HigherToposTheory.yonedaHomotopyFunctor
  , ``HigherToposTheory.inducedSieveOfEdge
  , ``HigherToposTheory.coveringSieveMonomorphisms
  , ``HigherToposTheory.IsGrothendieckSheaf
  , ``HigherToposTheory.grothendieckSheaves
  , ``HigherToposTheory.subterminalGrothendieckSheaves
  , ``HigherToposTheory.isLocal_of_isLimitDiagram
  , ``HigherToposTheory.isTruncatedObject_grothendieckSheaves_iff
  , ``HigherToposTheory.IsSieveClosed
  , ``HigherToposTheory.isGrothendieckSheaf_iff_isSieveClosed
  , ``HigherToposTheory.grothendieckTopologyNucleus
  , ``HigherToposTheory.mem_range_grothendieckTopologyNucleus_iff
  , ``HigherToposTheory.exists_categoricalEquivalence_subterminalGrothendieckSheaves_locale
  , ``HigherToposTheory.isLiteralZeroTopos_of_exists_subterminalGrothendieckSheaves
  , ``HigherToposTheory.canonicalLocaleGrothendieckTopology
  , ``HigherToposTheory.canonicalLocaleTopology
  , ``HigherToposTheory.canonicalLocaleClosedOrderIso
  , ``HigherToposTheory.exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos
  , ``HigherToposTheory.zeroTopos_unconditional_tfae
  , ``HigherToposTheory.zeroTopos_theorem_6421_tfae
  ]

-- FilteredInitialFiber
example : List Lean.Name := [
  ``HigherToposTheory.isLeftAnodyne_const_of_isHInitial,
  ``HigherToposTheory.isLeftCofinal_const_iff_isHInitial,
  ``HigherToposTheory.isCofinal_op_const_iff_isHInitial,
  ``HigherToposTheory.isLeftCofinal_initialFiber_of_isPullback,
  ``HigherToposTheory.isCofinal_op_initialFiber_of_isPullback,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_initialFiber_of_isPullback,
  ``HigherToposTheory.isLeftCofinal_initialFiberInclusion_of_isCartesianFibration,
  ``HigherToposTheory.isCofinal_op_initialFiberInclusion_of_isCartesianFibration,
  ``HigherToposTheory.simplicialGeometricWeakEquivalences_initialFiberInclusion_of_isCartesianFibration,
  ``HigherToposTheory.isWeaklyContractible_initialFiber_iff_of_isPullback,
  ``HigherToposTheory.isWeaklyContractible_initialFiber_iff_of_isCartesianFibration,
  ``HigherToposTheory.isKappaFiltered_initialFiber_of_isCartesianFibration,
  ``HigherToposTheory.isWeaklyContractible_initialFiber_of_isCartesianFibration,
  ``HigherToposTheory.isWeaklyContractible_initialFiber_of_isCartesianFibration_of_isFiltered,
  ``HigherToposTheory.trivialKanFibrations_initialFiber_of_isCartesianFibration_of_kanComplex,
  ``HigherToposTheory.kanComplex_and_isWeaklyContractible_initialFiber_of_isRightFibration,
  ``HigherToposTheory.exists_isKappaFiltered_isCartesianFibration_initialFiber_not_kanComplex]

-- TopologicalStronglySaturated
example : List Lean.Name :=
  [``HigherToposTheory.SubobjectVertex,
    ``HigherToposTheory.Subobject,
    ``HigherToposTheory.SubobjectVertex.arrow,
    ``HigherToposTheory.SubobjectVertex.arrow_mem_monomorphismArrows,
    ``HigherToposTheory.SubobjectVertex.ofArrow,
    ``HigherToposTheory.IsTopologicalStronglySaturated,
    ``HigherToposTheory.IsTopologicalStronglySaturated.stronglySaturatedClosure_inter_monomorphisms,
    ``HigherToposTheory.IsTopologicalLocalization,
    ``HigherToposTheory.isStableUnderSmallColimits_monomorphism_in_saturated,
    ``HigherToposTheory.small_subobject_of_generatesUnderSmallColimits,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_small_subobjects,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_locallySmall,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_localization_printedPresheaves,
    ``HigherToposTheory.exists_small_generators_of_accessible,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_accessible,
    ``HigherToposTheory.IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_presentable,
    ``HigherToposTheory.IsInfinityTopos.exists_small_monomorphism_generators,
    ``HigherToposTheory.IsInfinityTopos.isSmallGeneratedStronglySaturated,
    ``HigherToposTheory.IsInfinityTopos.exists_small_monomorphism_generators_of_topologicalLocalization]

-- LocalicTopoi
example : List Lean.Name :=
  [``HasLocalicEnvelope, ``IsNTopos.hasLocalicEnvelope_self, ``isNTopos_truncatedPresheaves,
    ``truncationRestriction, ``truncationRestriction_vertex, ``geometricVertex,
    ``isGeometricPushforward_of_categoricalEquivalences,
    ``isGeometricPushforward_iff_exists_geometricMorphism, ``functorOfVertex_geometricVertex,
    ``productGeometricMorphism, ``factorInclusion]

-- EffectiveGroupoidsInSpaces
example : List Lean.Name :=
  [``HigherToposTheory.htt61320,
    ``HigherToposTheory.IsGeometricRealization.isCechNerve_spaces,
    ``HigherToposTheory.IsGeometricRealization.isLimitDiagram_augmentationPullbackSquare_spaces,
    ``HigherToposTheory.AugmentedSimplicialObjectIn.isCartesianEdge_decalage_augmentation_iff,
    ``HigherToposTheory.AugmentedSimplicialObjectIn.decalageTransformation_restrict,
    ``HigherToposTheory.RelativeNerve.isKanHomotopyCartesian_relativeNerveArrowFiber,
    ``HigherToposTheory.RelativeNerve.isKanHomotopyCartesian_relativeNerveArrowFiber_of_kan,
    ``HigherToposTheory.RelativeNerve.isKanHomotopyCartesian_relativeNerveCocone,
    ``HigherToposTheory.liftedNerveEdgeHom,
    ``HigherToposTheory.liftedNerveRightConeIso,
    ``HigherToposTheory.isCartesianEdge_liftedNerveCocone_spaces]

-- Filtered colimits in left exact localizations (HTT Example 7.3.4.6)
example : List Lean.Name := [
  ``IsLocalizationEndofunctor.leftExactColimitSection,
  ``IsLocalizationEndofunctor.hasLeftExactFilteredColimits_essentialImage,
  ``IsLocalizationEndofunctor.admitsFiniteColimits_op_essentialImage,
  ``IsLocalizationEndofunctor.filteredColimitsAreLeftExact_essentialImage]

-- Filtered colimits in ∞-topoi (HTT Example 7.3.4.7)
example : List Lean.Name := [
  ``IsQuasicategoryLeftAdjoint.leftExactColimitSection_of_reflective,
  ``IsQuasicategoryLeftAdjoint.admitsFiniteColimits_op_of_reflective,
  ``FunctorFilteredColimits.LeftExactColimit.nonempty_of_iso,
  ``FunctorFilteredColimits.LeftExactColimit.nonempty_ulift,
  ``isLeftExact_uliftFunctor_map,
  ``hasLeftExactFilteredColimits_printedPresheaves,
  ``PresheafAmbient.hasLeftExactFilteredColimits_presheaves,
  ``PresheafAmbient.hasLeftExactFilteredColimits_presheaves_self,
  ``IsInfinityTopos.leftExactColimit_of_presheaves,
  ``IsInfinityTopos.hasLeftExactFilteredColimits_of_presheaves,
  ``IsInfinityTopos.hasLeftExactFilteredColimits,
  ``IsInfinityTopos.hasLeftExactFilteredColimits_self,
  ``IsInfinityTopos.filteredColimitsAreLeftExact]

-- SemitoposSlices (HTT Definition 6.2.3.1, Remark 6.2.3.3)
example : List Lean.Name :=
  [``IsSemitopos,
    ``isSemitopos_iff,
    ``IsSemitopos.isEffectiveGroupoid_of_isCechNerve,
    ``IsSemitopos.admitsSmallColimits,
    ``IsSemitopos.isCartesianFibration_arrowTarget,
    ``IsRightFibration.isLimitDiagram_iff_comp_horn₂₂,
    ``IsRightFibration.isLimitDiagram_iff_comp_faceCospan,
    ``IsRightFibration.isCartesianTransformation_iff_comp,
    ``IsRightFibration.isCechNerve_iff_comp,
    ``HasSmallUniversalColimits.simplicialOvercategory,
    ``effectiveCechNerves_simplicialOvercategory,
    ``IsSemitopos.simplicialOvercategory_of_point,
    ``IsSemitopos.simplicialOvercategory]

-- Hypercoverings (HTT Definition 6.5.3.2 & Remark 6.5.3.3)
example : List Lean.Name :=
  [``HigherToposTheory.coskeletonPrevDegree,
    ``HigherToposTheory.simplexVertex,
    ``HigherToposTheory.evalAtDegree,
    ``HigherToposTheory.SimplicialObjectIn.faceMap,
    ``HigherToposTheory.SimplicialObjectIn.face₀,
    ``HigherToposTheory.SimplicialObjectIn.face₁,
    ``HigherToposTheory.SimplicialObjectIn.edgeAtDegree,
    ``HigherToposTheory.IsCoskeletonUnit,
    ``HigherToposTheory.IsCoskeletonUnit.exists_iso_comp,
    ``HigherToposTheory.IsCoskeletonUnit.areHomotopic_degree,
    ``HigherToposTheory.IsCoskeletonUnit.isEffectiveEpimorphism_degree_iff,
    ``HigherToposTheory.isCoskeletonUnit_adjunctionUnit,
    ``HigherToposTheory.IsHypercovering,
    ``HigherToposTheory.IsEffectiveHypercovering,
    ``HigherToposTheory.IsEffectiveHypercovering.isHypercovering,
    ``HigherToposTheory.isHypercovering_iff_of_units,
    ``HigherToposTheory.isHypercovering_iff_forall_rightExtension,
    ``HigherToposTheory.IsInfinityTopos.admitsCountableLimits,
    ``HigherToposTheory.IsEffectiveHypercovering.isFinal_of_isGeometricRealization,
    ``HigherToposTheory.isEffectiveHypercovering_iff_of_isGeometricRealization,
    ``HigherToposTheory.isPointwiseRightKan_bot_iff,
    ``HigherToposTheory.isCoskeletonUnit_bot_iff,
    ``HigherToposTheory.isFinal_of_isCoskeletonUnit_bot,
    ``HigherToposTheory.isFinal_coskeleton_bot_degree_zero,
    ``HigherToposTheory.isHypercovering_degree_zero_iff,
    ``HigherToposTheory.IsHypercovering.isEffectiveEpimorphism_to_isFinal,
    ``HigherToposTheory.zeroProductConeIndex,
    ``HigherToposTheory.simplicialProductCone,
    ``HigherToposTheory.isPointwiseRightKan_zero_iff,
    ``HigherToposTheory.isProductDiagram_and_isIso_degree_zero_of_isCoskeletonUnit_zero,
    ``HigherToposTheory.areHomotopic_coskeletonUnit_zero_degree_one,
    ``HigherToposTheory.IsHypercovering.isEffectiveEpimorphism_to_binaryProduct,
    ``HigherToposTheory.isHypercovering_degree_one_iff,
    ``HigherToposTheory.IsPointwiseRightKan.precomp_of_range_eq_fullSubcategory,
    ``HigherToposTheory.isPointwiseRightKan_iff_of_middleExtension,
    ``HigherToposTheory.IsPointwiseRightKan.of_le,
    ``HigherToposTheory.isPointwiseRightKan_zero_of_isCechNerve_isFinal,
    ``HigherToposTheory.isHypercovering_of_isCechNerveOf_isFinal,
    ``HigherToposTheory.isEffectiveHypercovering_of_isCechNerveOf_isFinal,
    ``HigherToposTheory.isEffectiveHypercovering_const_of_isFinal]

-- AccessibleCoproducts (HTT Lemma 5.4.7.1, Definition 5.4.2.1)
example : List Lean.Name :=
  [``HigherToposTheory.sigmaObjEquiv,
    ``HigherToposTheory.sigmaObjEquiv_ι,
    ``HigherToposTheory.sigmaObjEquiv_symm_mk,
    ``HigherToposTheory.sigmaComp,
    ``HigherToposTheory.sigmaComp_ι,
    ``HigherToposTheory.sigmaObjEquiv_map,
    ``HigherToposTheory.sigmaComp_map,
    ``HigherToposTheory.sigma_ι_app_injective,
    ``HigherToposTheory.mono_sigma_ι,
    ``HigherToposTheory.sigma_ι_app_ne,
    ``HigherToposTheory.existsUnique_factor_sigma_ι,
    ``HigherToposTheory.sigmaComp_eq_of_edge,
    ``HigherToposTheory.sigmaComp_eq_of_map_edge,
    ``HigherToposTheory.sigmaComp_eq_of_homotopyCategory_hom,
    ``HigherToposTheory.sigmaComp_stdSimplex_const,
    ``HigherToposTheory.sigmaComp_join_const,
    ``HigherToposTheory.existsUnique_factor_sigma_ι_rightCone,
    ``HigherToposTheory.IsKappaFiltered.nonempty_vertices,
    ``HigherToposTheory.sigmaComp_eq_of_isKappaFiltered,
    ``HigherToposTheory.exists_factor_sigma_ι_of_isKappaFiltered,
    ``HigherToposTheory.quasicategory_sigmaObj,
    ``HigherToposTheory.isIso_rightMappingSpaceMap_sigma_ι,
    ``HigherToposTheory.isFullyFaithful_sigma_ι,
    ``HigherToposTheory.isEmpty_rightMappingSpace_sigma_ι_of_ne,
    ``HigherToposTheory.isEssentiallySmallSpace_of_isEmpty,
    ``HigherToposTheory.isLocallySmallQuasicategory_sigmaObj_iff,
    ``HigherToposTheory.isFullyFaithful_sigmaMap,
    ``HigherToposTheory.isIso_simplicialUndercategoryChange_sigma_ι,
    ``HigherToposTheory.isColimitDiagram_comp_sigma_ι_iff,
    ``HigherToposTheory.hasSmallKappaFilteredColimits_sigmaObj_iff,
    ``HigherToposTheory.isKappaCompactObject_sigma_ι_iff,
    ``HigherToposTheory.IsKappaAccessibleQuasicategory.of_hasSharpCardinalBound_general,
    ``HigherToposTheory.isKappaAccessibleQuasicategory_sigmaObj_iff,
    ``HigherToposTheory.isAccessibleQuasicategory_sigmaObj_iff,
    ``HigherToposTheory.isKappaAccessibleQuasicategory_empty,
    ``HigherToposTheory.isAccessibleQuasicategory_empty,
    ``HigherToposTheory.IsIndKappaAccessible,
    ``HigherToposTheory.IsIndAccessible,
    ``HigherToposTheory.isKappaAccessibleQuasicategory_indObjects,
    ``HigherToposTheory.IsIndKappaAccessible.isKappaAccessibleQuasicategory,
    ``HigherToposTheory.IsIndAccessible.isAccessibleQuasicategory]

-- EfficientGroupoidRelations and OrdinaryEfficientGroupoids (HTT 6.4.3.1, 6.4.3.2, 6.4.3.3)
example : List Lean.Name := [
  ``groupoidPairCone,
  ``groupoidPairVertex,
  ``IsNEfficientGroupoid,
  ``IsNEfficientGroupoid.isGroupoidObject,
  ``IsNEfficientGroupoid.mono,
  ``IsEfficientGroupoid,
  ``isEfficientGroupoid_coe,
  ``isEfficientGroupoid_top,
  ``IsEfficientGroupoid.mono,
  ``exists_groupoidMatchingEdge_to_productCone,
  ``isNEfficientGroupoid_iff_isTruncatedMorphism_of_productCone,
  ``isNEfficientGroupoid_iff_isTruncatedMorphism_of_homotopyFactors,
  ``groupoidMatchingMap,
  ``isNEfficientGroupoid_iff_representable,
  ``effectiveGroupoidsAreNEfficient_iff_forall_isNEfficientGroupoid,
  ``effectiveGroupoidsAreEfficient_iff_forall_isEfficientGroupoid,
  ``categoricallyEquivalentToNCategory_iff_forall_effectiveGroupoid_isNEfficient,
  ``ordinarySimplicialObjectToNerve,
  ``ordinarySimplicialObjectEquiv,
  ``nerveConeIso,
  ``nerveConeDiagram,
  ``isLimitDiagram_nerveConeDiagram_iff,
  ``isLimitDiagram_faceSquareDiagram_nerve_iff,
  ``nerveRightMappingSpaceIsoConst,
  ``isTruncatedObject_groupoidPairVertex_nerve_iff,
  ``isNEfficientGroupoid_two_nerve_iff,
  ``isHomEquivalenceRelation_iff_isEquivalenceRelation,
  ``InternalEquivalenceRelation,
  ``equivalenceRelationOfOneEfficientGroupoid,
  ``oneEfficientGroupoidToRelation,
  ``oneEfficientGroupoidToRelation_fullyFaithful,
  ``groupoidSimplicialObjectOfRelation,
  ``isNEfficientGroupoid_one_of_relation,
  ``oneEfficientGroupoidEquivalence,
  ``oneEfficientGroupoidSubcomplex,
  ``oneEfficientGroupoidSubcomplexIso,
  ``oneEfficientGroupoidNerveComparison,
  ``isCategoricalEquivalence_oneEfficientGroupoidNerveComparison]

-- LocalObjectsAndEquivalences (HTT Definition 5.5.4.1)
example : List Lean.Name :=
  [``IsSLocalObject,
    ``IsSEquivalence,
    ``localObjectProperty,
    ``localObjectsSubcategory,
    ``isSLocalObject_iff_isLocal,
    ``isSEquivalence_iff_isLocalEquivalence,
    ``isSLocalObject_iff_nativePrecomposition,
    ``isSEquivalence_iff_nativePrecomposition,
    ``isSLocalObject_iff_eHomWhiskerRight,
    ``isSEquivalence_iff_eHomWhiskerRight,
    ``isSLocalObject_range_iff_localizationLeftAdjoints,
    ``sEquivalences_eq_arrowsInvertedBy,
    ``isLocalizationMorphism_localObjectProperty_iff,
    ``IsSLocalObject.of_iso,
    ``isSLocalObject_iff_of_iso,
    ``isClosedUnderIsomorphisms_localObjectProperty,
    ``isSEquivalence_of_mem,
    ``isSEquivalence_of_isEquivalenceEdge,
    ``isSEquivalence_empty_iff,
    ``isSEquivalence_twoOfThree,
    ``IsSEquivalence.of_isEdgeRetract,
    ``isSEquivalence_iff_of_homMk_eq,
    ``isEquivalenceEdge_of_isSEquivalence,
    ``isSEquivalence_iff_isEquivalenceEdge_of_isSLocalObject,
    ``IsSLocalObject.anti,
    ``localObjects_anti,
    ``IsSEquivalence.mono,
    ``sEquivalences_mono,
    ``isSLocalObject_sEquivalences_iff,
    ``localObjects_sEquivalences,
    ``isSEquivalence_sEquivalences_iff,
    ``galoisConnection_localObjects]

-- PresentableSubcategories (HTT Definition 5.5.3.1)
example : List Lean.Name :=
  [``HigherToposTheory.PreservesSmallLimits,
    ``HigherToposTheory.IsAccessibleFunctor,
    ``HigherToposTheory.prLAt,
    ``HigherToposTheory.prRAt,
    ``HigherToposTheory.prL,
    ``HigherToposTheory.prR,
    ``HigherToposTheory.mem_prL_obj_zero_iff,
    ``HigherToposTheory.mem_prR_obj_zero_iff,
    ``HigherToposTheory.mem_prL_obj_one_iff,
    ``HigherToposTheory.mem_prR_obj_one_iff,
    ``HigherToposTheory.mem_prL_edgeEquiv_symm_iff,
    ``HigherToposTheory.mem_prR_edgeEquiv_symm_iff,
    ``HigherToposTheory.quasicategory_prL,
    ``HigherToposTheory.quasicategory_prR,
    ``HigherToposTheory.innerFibration_prL_ι,
    ``HigherToposTheory.innerFibration_prR_ι,
    ``HigherToposTheory.mem_prL_of_isIso_source,
    ``HigherToposTheory.mem_prR_of_isIso_source,
    ``HigherToposTheory.prLPullbackIso,
    ``HigherToposTheory.prRPullbackIso,
    ``HigherToposTheory.prLOpIso,
    ``HigherToposTheory.prLOpIso_hom_ι,
    ``HigherToposTheory.quasicategory_largePrLOp,
    ``HigherToposTheory.mem_prL_of_isQuasicategoryLeftAdjoint,
    ``HigherToposTheory.mem_prR_of_isQuasicategoryLeftAdjoint]

-- TruncatedHomotopyDetection
example : List Lean.Name :=
  [``HigherToposTheory.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup,
    ``HigherToposTheory.isTruncatedMorphism_neg_two_iff_isNConnective_top,
    ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup,
    ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_iff_forall_isFinal_of_isRelativeSphereHomotopyGroup,
    ``HigherToposTheory.IsInfinityTopos.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall,
    ``HigherToposTheory.exists_truncatedMorphism_spaces_trivialHomotopyGroups_not_equiv,
    ``HigherToposTheory.exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere,
    ``HigherToposTheory.exists_infinityTopos_infinityConnective_not_isTruncatedMorphism]

-- SheafLimitEquivalence (HTT 7.3.3.2, 7.3.3.3)
example : List Lean.Name :=
  [ ``HigherToposTheory.limitConeApex
  , ``HigherToposTheory.coneVertex
  , ``HigherToposTheory.coneComparisonApexEdge
  , ``HigherToposTheory.exists_coneComparisonEdge
  , ``HigherToposTheory.coneComparisonApexEdge_homMk_unique
  , ``HigherToposTheory.isLimitDiagram_iff_isEquivalence_coneComparison
  , ``HigherToposTheory.isLimitDiagram_iff_isEquivalenceEdge_coneComparison
  , ``HigherToposTheory.posetRightCone
  , ``HigherToposTheory.presheafOp
  , ``HigherToposTheory.isSheaf_iff_isColimitDiagram_op
  , ``HigherToposTheory.isLimitDiagram_posetCone_iff_isEquivalence_comparison
  , ``HigherToposTheory.isSheaf_iff_comparisonMap_isEquivalence
  , ``HigherToposTheory.isSheaf_iff_exists_limit_and_comparison
  , ``HigherToposTheory.openGrothendieckTopology
  , ``HigherToposTheory.mem_openGrothendieckTopology_iff_isCoveringSieve
  , ``HigherToposTheory.nerveOpensOpLiftIso
  , ``HigherToposTheory.presheavesOpensIso
  , ``HigherToposTheory.presheavesOpensIso_hom_vertex
  , ``HigherToposTheory.mem_sheavesOnSite_iff_isSheaf
  , ``HigherToposTheory.sheavesOnSite_eq_preimage_sheavesOfSpace
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace_hom_ι
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpace_inv_ι
  , ``HigherToposTheory.sheavesOnSiteIsoSheavesOfSpaceULift
  , ``HigherToposTheory.categoricalEquivalences_sheavesOnSiteToSheavesOfSpace ]

-- RightFibrationCategory (HTT Notation 2.2.3.8)
example : List Lean.Name :=
  [ ``HigherToposTheory.sliceSimplicialCategory,
    ``HigherToposTheory.rightFibrationProperty,
    ``HigherToposTheory.RFib,
    ``HigherToposTheory.RFib.mem_iff,
    ``HigherToposTheory.RFib.mem_overMk_iff,
    ``HigherToposTheory.RFib.simplicialCategory,
    ``HigherToposTheory.RFib.sHomIsoSectionSpace,
    ``HigherToposTheory.RFib.kanComplex_sHom,
    ``HigherToposTheory.RFib.quasicategory_simplicialNerve,
    ``HigherToposTheory.RFib.mem_of_isFibrant,
    ``HigherToposTheory.RFib.isFibrant_of_mem,
    ``HigherToposTheory.RFib.mem_iff_isFibrant,
    ``HigherToposTheory.RFib.mem_overMk_iff_isFibrant,
    ``HigherToposTheory.RFib.mem_iff_isCofibrant_and_isFibrant,
    ``HigherToposTheory.RFib.mem_iff_contravariantBifibrant,
    ``HigherToposTheory.RFib.toContravariantBifibrant,
    ``HigherToposTheory.RFib.toContravariantBifibrant_comp,
    ``HigherToposTheory.RFib.contravariantBifibrantToRightFibration_comp,
    ``HigherToposTheory.RFib.equivContravariantBifibrant,
    ``HigherToposTheory.RFib.equivContravariantFibrant,
    ``HigherToposTheory.RFib.isClosedUnderIsomorphisms,
    ``HigherToposTheory.RFib.mem_pullback,
    ``HigherToposTheory.RFib.pullback,
    ``HigherToposTheory.RFib.pullbackEnriched,
    ``HigherToposTheory.RFib.pullbackNerveMap ]

-- FlatModuleIndCompletion
example : List Lean.Name := [
  ``HigherToposTheory.FlatModuleIndCompletion.BalancedTensor,
  ``HigherToposTheory.FlatModuleIndCompletion.IsFlatModule,
  ``HigherToposTheory.FlatModuleIndCompletion.isFlatModule_tfae,
  ``HigherToposTheory.FlatModuleIndCompletion.isFlatModule_iff_moduleFlat,
  ``HigherToposTheory.FlatModuleIndCompletion.flatModuleIndEquivalence,
  ``HigherToposTheory.FlatModuleIndCompletion.flatModuleIndCompInclusion,
  ``HigherToposTheory.FlatModuleIndCompletion.flatModuleIndOnGenerators,
  ``HigherToposTheory.FlatModuleIndCompletion.isFinitelyPresentable_flatModuleCat_iff,
  ``HigherToposTheory.FlatModuleIndCompletion.isFinitelyPresentable_indFiniteFree_iff,
  ``HigherToposTheory.FlatModuleIndCompletion.firstFactorFlat_isFinitelyPresentable,
  ``HigherToposTheory.FlatModuleIndCompletion.firstFactor_not_free,
  ``HigherToposTheory.FlatModuleIndCompletion.firstFactorFlat_not_mem_essImage_finiteFree,
  ``HigherToposTheory.FlatModuleIndCompletion.exists_compact_flatModule_not_free]

-- EnrichedDiagramClassesComplete (HTT Definition A.3.3.1)
example : List Lean.Name := [
  ``EnrichedFunctorCategory.injectiveCofibrations_iff,
  ``EnrichedFunctorCategory.projectiveFibrations_iff,
  ``EnrichedFunctorCategory.diagramWeakEquivalences_iff,
  ``EnrichedFunctorCategory.injectiveFibrations_iff,
  ``EnrichedFunctorCategory.projectiveCofibrations_iff,
  ``EnrichedFunctorCategory.injectiveTrivialCofibrations_eq,
  ``EnrichedFunctorCategory.projectiveTrivialFibrations_eq,
  ``EnrichedFunctorCategory.projectiveCofibrations_le_injectiveCofibrations,
  ``EnrichedFunctorCategory.projectiveTrivialCofibrations_le_injectiveTrivialCofibrations,
  ``EnrichedFunctorCategory.injectiveTrivialFibrations_le_projectiveTrivialFibrations,
  ``EnrichedFunctorCategory.projectiveModel_classes_eq,
  ``EnrichedFunctorCategory.injectiveModel_classes_eq,
  ``EnrichedFunctorCategory.identity_quillenEquivalence_enrichedDiagramModels,
  ``EnrichedFunctorCategory.exists_enrichedDiagramModelStructures_classes,
  ``EnrichedFunctorCategory.exists_enrichedDiagramRestrictionQuillen_classes]

-- AccessibleFunctorCategories (HTT Notation 5.4.2.12)
example : List Lean.Name :=
  [``HigherToposTheory.AccessibleFunctors.IsAccessibleFunctor,
    ``HigherToposTheory.accessibleFunctorProperty,
    ``HigherToposTheory.accessibleFunctors,
    ``HigherToposTheory.accessibleFunctors_quasicategory,
    ``HigherToposTheory.isFullyFaithful_accessibleFunctors_ι,
    ``HigherToposTheory.isClosedUnderIsomorphisms_accessibleFunctorProperty,
    ``HigherToposTheory.mem_accessibleFunctors_of_iso,
    ``HigherToposTheory.mem_accessibleFunctors_obj_zero,
    ``HigherToposTheory.mem_accessibleFunctors_obj_zero_iff_functionSpace,
    ``HigherToposTheory.mem_accessibleFunctors_obj,
    ``HigherToposTheory.mem_accessibleFunctors_obj_one,
    ``HigherToposTheory.accessibleFunctorsVertexEquiv,
    ``HigherToposTheory.accessibleFunctorsEdgeEquiv,
    ``HigherToposTheory.accessibleFunctorsIdVertex,
    ``HigherToposTheory.functorSimplicialSetComp,
    ``HigherToposTheory.accessibleFunctorsComp,
    ``HigherToposTheory.accessibleFunctorsComp_ι,
    ``HigherToposTheory.accessibleFunctorsComp_vertex,
    ``HigherToposTheory.accessibleFunctorsPre,
    ``HigherToposTheory.accessibleFunctorsPost]

-- LocalicTopoi
example : List Lean.Name :=
  [``HasLocalicEnvelope, ``IsNTopos.hasLocalicEnvelope_self, ``isNTopos_truncatedPresheaves,
    ``truncationRestriction, ``truncationRestriction_vertex, ``geometricVertex,
    ``isGeometricPushforward_of_categoricalEquivalences]

-- ZeroTopoiGeometricMorphisms
example : List Lean.Name :=
  [``exists_geometricMorphisms_nerve_iso, ``specializationOrderIsoFrameHom,
    ``specializationOrderIsoFrameHom_apply, ``SpecializationOrderedMap.toContinuousMap,
    ``posetNerveEval_le_of_categoricalEquivalences, ``fullSubcategory_quasicategory,
    ``functorSimplicialSet_quasicategory]

-- WalkingArrowProductNoncofibrancy (HTT Remark 1.2.7.1, simplicial witness)
example : List Lean.Name :=
  [``HigherToposTheory.WalkingArrowProduct.labelMap_lifts_monos,
    ``HigherToposTheory.WalkingArrowProduct.labelMap_rlp_monomorphisms,
    ``HigherToposTheory.WalkingArrowProduct.noSquareLift,
    ``HigherToposTheory.WalkingArrowProduct.enriched_no_section,
    ``HigherToposTheory.WalkingArrowProduct.enriched_hom_rlp,
    ``HigherToposTheory.WalkingArrowProduct.squareIsProduct,
    ``HigherToposTheory.WalkingArrowProduct.intervalIso,
    ``HigherToposTheory.WalkingArrowProduct.squareIsoProduct,
    ``HigherToposTheory.WalkingArrowProduct.rightClass_iff_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.obj_lift_iff_llp,
    ``HigherToposTheory.WalkingArrowProduct.w_lifts,
    ``HigherToposTheory.WalkingArrowProduct.interval_lifts,
    ``HigherToposTheory.WalkingArrowProduct.walkingArrow_llp_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.interval_llp_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.viaAVertex_ne_viaBVertex,
    ``HigherToposTheory.WalkingArrowProduct.viaEdge_δ1,
    ``HigherToposTheory.WalkingArrowProduct.viaEdge_δ0,
    ``HigherToposTheory.WalkingArrowProduct.resolution_map_viaAVertex_eq_viaBVertex,
    ``HigherToposTheory.WalkingArrowProduct.resolution_right,
    ``HigherToposTheory.WalkingArrowProduct.resolution_mem_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.resolution_mem_bergnerWeakEquivalences,
    ``HigherToposTheory.WalkingArrowProduct.square_not_lifts,
    ``HigherToposTheory.WalkingArrowProduct.square_not_llp_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.not_llp_bergnerGenerators_rlp_of_isProduct,
    ``HigherToposTheory.WalkingArrowProduct.walkingArrowProduct_not_llp_bergnerGenerators_rlp,
    ``HigherToposTheory.WalkingArrowProduct.walkingArrow_isCofibrant,
    ``HigherToposTheory.WalkingArrowProduct.not_isCofibrant_of_isProduct,
    ``HigherToposTheory.WalkingArrowProduct.walkingArrowProduct_not_isCofibrant,
    ``HigherToposTheory.WalkingArrowProduct.walkingArrow_cofibrant_and_product_not_cofibrant]

-- Non-vacuity check: Bergner model category actually exists via `exists_bergnerModelCategory_quillenEquivalence`
example : ∃ M : HomotopicalAlgebra.ModelCategory SmallSimplicialCategory.{0},
    letI := M
    HomotopicalAlgebra.IsCofibrant HigherToposTheory.WalkingArrowProduct.W.{0} ∧
      ¬ HomotopicalAlgebra.IsCofibrant
          (SimplicialCategoryProduct.obj
            HigherToposTheory.WalkingArrowProduct.W.{0}
            HigherToposTheory.WalkingArrowProduct.W.{0}) := by
  obtain ⟨M, -, hC, -⟩ :=
    HigherToposTheory.JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{0}
  let := M
  exact ⟨M, HigherToposTheory.WalkingArrowProduct.walkingArrow_cofibrant_and_product_not_cofibrant hC⟩

-- ShapeMappingTests
example : List Lean.Name :=
  [``HigherToposTheory.ShapeMappingTests.productOver,
    ``HigherToposTheory.ShapeMappingTests.productArrow,
    ``HigherToposTheory.ShapeMappingTests.singularPrecomp,
    ``HigherToposTheory.ShapeMappingTests.singularPrecomp_val,
    ``HigherToposTheory.ShapeMappingTests.singularPrecomp_id,
    ``HigherToposTheory.ShapeMappingTests.singularPrecomp_comp,
    ``HigherToposTheory.ShapeMappingTests.relativeSingularRestrict_productOver,
    ``HigherToposTheory.ShapeMappingTests.singularPrecompHomotopy,
    ``HigherToposTheory.ShapeMappingTests.hasSimplicialHomotopyInverse_singularPrecomp_of_homotopyEquiv,
    ``HigherToposTheory.ShapeMappingTests.FamilySimplex,
    ``HigherToposTheory.ShapeMappingTests.family,
    ``HigherToposTheory.ShapeMappingTests.toContinuousMap,
    ``HigherToposTheory.ShapeMappingTests.family_map_apply,
    ``HigherToposTheory.ShapeMappingTests.pre,
    ``HigherToposTheory.ShapeMappingTests.pre_app_apply,
    ``HigherToposTheory.ShapeMappingTests.pre_id,
    ``HigherToposTheory.ShapeMappingTests.pre_comp,
    ``HigherToposTheory.ShapeMappingTests.post,
    ``HigherToposTheory.ShapeMappingTests.post_app_apply,
    ``HigherToposTheory.ShapeMappingTests.post_id,
    ``HigherToposTheory.ShapeMappingTests.post_comp,
    ``HigherToposTheory.ShapeMappingTests.pre_post,
    ``HigherToposTheory.ShapeMappingTests.preHomotopy,
    ``HigherToposTheory.ShapeMappingTests.postHomotopy,
    ``HigherToposTheory.ShapeMappingTests.hasSimplicialHomotopyInverse_pre_of_homotopyEquiv,
    ``HigherToposTheory.ShapeMappingTests.hasSimplicialHomotopyInverse_post_of_homotopyEquiv,
    ``HigherToposTheory.ShapeMappingTests.simplicialGeometricWeakEquivalences_pre_of_homotopyEquiv,
    ``HigherToposTheory.ShapeMappingTests.sectionIso,
    ``HigherToposTheory.ShapeMappingTests.sectionIso_pre,
    ``HigherToposTheory.ShapeMappingTests.sectionIso_post,
    ``HigherToposTheory.ShapeMappingTests.sectionIso_restrict,
    ``HigherToposTheory.ShapeMappingTests.topPreimageMap,
    ``HigherToposTheory.ShapeMappingTests.topSectionIso,
    ``HigherToposTheory.ShapeMappingTests.topSectionIso_pre,
    ``HigherToposTheory.ShapeMappingTests.topSectionIso_post,
    ``HigherToposTheory.ShapeMappingTests.family_kanComplex,
    ``HigherToposTheory.ShapeMappingTests.simplicialGeometricWeakEquivalences_pre_iff_hasSimplicialHomotopyInverse,
    ``HigherToposTheory.ShapeMappingTests.zeroSimplex,
    ``HigherToposTheory.ShapeMappingTests.vertex,
    ``HigherToposTheory.ShapeMappingTests.ofVertex,
    ``HigherToposTheory.ShapeMappingTests.ofVertex_vertex,
    ``HigherToposTheory.ShapeMappingTests.vertex_ofVertex,
    ``HigherToposTheory.ShapeMappingTests.vertex_iff,
    ``HigherToposTheory.ShapeMappingTests.vertex_surj,
    ``HigherToposTheory.ShapeMappingTests.pre_vertex,
    ``HigherToposTheory.ShapeMappingTests.post_vertex,
    ``HigherToposTheory.ShapeMappingTests.mapπ₀_eq_of_homotopy,
    ``HigherToposTheory.ShapeMappingTests.bijective_mapπ₀_of_hasSimplicialHomotopyInverse,
    ``HigherToposTheory.ShapeMappingTests.exists_homotopyEquiv_of_twoTargetPiZeroTest,
    ``HigherToposTheory.ShapeMappingTests.pre_bijective_mapπ₀_of_homotopyEquiv,
    ``HigherToposTheory.ShapeMappingTests.exists_homotopyEquiv_iff_twoTargetPiZeroTest,
    ``HigherToposTheory.ShapeMappingTests.exists_homotopyEquiv_iff_twoTargetSimplicialHomotopyInverse]

-- SemisimplicialObjects (HTT Notation 6.5.3.6)
example : List Lean.Name :=
  [``HigherToposTheory.semiSimplexToSimplex_obj_bijective,
    ``HigherToposTheory.semiSimplexToSimplex_map_injective,
    ``HigherToposTheory.le_of_semiSimplexHom,
    ``HigherToposTheory.semiSimplexHomEquivStrictMono,
    ``HigherToposTheory.semiSimplexHomEquivInjective,
    ``HigherToposTheory.mem_range_toSimplexCategory_map_iff,
    ``HigherToposTheory.mem_range_toSimplexCategory_map_iff_strictMono,
    ``HigherToposTheory.mem_range_toSimplexCategory_map_iff_mono,
    ``HigherToposTheory.semiSimplexδ,
    ``HigherToposTheory.toSimplexCategory_map_semiSimplexδ,
    ``HigherToposTheory.not_mem_range_toSimplexCategory_map_σ,
    ``HigherToposTheory.semiSimplexCategoryNerve,
    ``HigherToposTheory.semiSimplexCategoryNerveZeroIso,
    ``HigherToposTheory.semiSimplexCategoryNerveInclusion,
    ``HigherToposTheory.semiSimplexNerveOpInclusion,
    ``HigherToposTheory.semiSimplexNerveOpIso,
    ``HigherToposTheory.simplexNerveOpIso,
    ``HigherToposTheory.semiSimplexInclusion_comp_simplexNerveOpIso_hom,
    ``HigherToposTheory.isCofinal_semiSimplexInclusion,
    ``HigherToposTheory.isCofinal_semiSimplexNerveOpInclusion,
    ``HigherToposTheory.SemisimplicialObjectIn,
    ``HigherToposTheory.semisimplicialObjectCategory,
    ``HigherToposTheory.SemisimplicialObjectIn.degree,
    ``HigherToposTheory.SemisimplicialObjectIn.degree_comp,
    ``HigherToposTheory.SemisimplicialObjectIn.yonedaEquiv_degree,
    ``HigherToposTheory.SemisimplicialObjectIn.face,
    ``HigherToposTheory.SemisimplicialObjectIn.face_comp,
    ``HigherToposTheory.SemisimplicialObjectIn.face_source,
    ``HigherToposTheory.SemisimplicialObjectIn.face_target,
    ``HigherToposTheory.SimplicialObjectIn.toSemisimplicial,
    ``HigherToposTheory.SimplicialObjectIn.toSemisimplicial_degree,
    ``HigherToposTheory.SimplicialObjectIn.toSemisimplicial_comp,
    ``HigherToposTheory.simplicialToSemisimplicialRestriction,
    ``HigherToposTheory.simplicialToSemisimplicialRestriction_natural,
    ``HigherToposTheory.simplicialToSemisimplicialRestriction_vertex,
    ``HigherToposTheory.isColimitDiagram_toSemisimplicial_iff,
    ``HigherToposTheory.isCoskeletal_iff_isSemiCoskeletal_toSemisimplicial,
    ``HigherToposTheory.ordinarySemisimplicialObjectNerveIso,
    ``HigherToposTheory.semisimplicialObjectOfFunctor,
    ``HigherToposTheory.semisimplicialObjectOfFunctor_degree,
    ``HigherToposTheory.toSemisimplicial_of_ordinarySimplicialObject]

-- BarycentricEpsilonMaps (corrected HTT Remark 7.2.3.3, finite-stage)
example : List Lean.Name :=
  [``HigherToposTheory.BarycentricEpsilonMaps.Skeleton,
    ``HigherToposTheory.BarycentricEpsilonMaps.star,
    ``HigherToposTheory.BarycentricEpsilonMaps.mem_star_iff,
    ``HigherToposTheory.BarycentricEpsilonMaps.isOpen_star,
    ``HigherToposTheory.BarycentricEpsilonMaps.exists_mem_star,
    ``HigherToposTheory.BarycentricEpsilonMaps.barycentric_subordinate,
    ``HigherToposTheory.BarycentricEpsilonMaps.HasMeshApproximations,
    ``HigherToposTheory.BarycentricEpsilonMaps.hasMeshApproximations_of_hasFiniteCoveringDimLE,
    ``HigherToposTheory.BarycentricEpsilonMaps.dist_lt_of_eq,
    ``HigherToposTheory.BarycentricEpsilonMaps.HasMeshApproximations.exists_diam_lt,
    ``HigherToposTheory.BarycentricEpsilonMaps.hasCoveringDimLE_of_hasMeshApproximations,
    ``HigherToposTheory.BarycentricEpsilonMaps.hasCoveringDimLE_iff_hasMeshApproximations,
    ``HigherToposTheory.BarycentricEpsilonMaps.hasFiniteCoveringDimLE_iff_hasMeshApproximations,
    ``HigherToposTheory.BarycentricEpsilonMaps.carrierSet,
    ``HigherToposTheory.BarycentricEpsilonMaps.Carrier,
    ``HigherToposTheory.BarycentricEpsilonMaps.isClosed_carrierSet,
    ``HigherToposTheory.BarycentricEpsilonMaps.isCompact_carrierSet,
    ``HigherToposTheory.BarycentricEpsilonMaps.carrier_support_card_le,
    ``HigherToposTheory.BarycentricEpsilonMaps.intoCarrier,
    ``HigherToposTheory.BarycentricEpsilonMaps.intoCarrier_val,
    ``HigherToposTheory.BarycentricEpsilonMaps.refine_given_map,
    ``HigherToposTheory.BarycentricEpsilonMaps.bond,
    ``HigherToposTheory.BarycentricEpsilonMaps.bond_val,
    ``HigherToposTheory.BarycentricEpsilonMaps.bond_weights,
    ``HigherToposTheory.BarycentricEpsilonMaps.bond_support,
    ``HigherToposTheory.BarycentricEpsilonMaps.carrierHomotopy,
    ``HigherToposTheory.BarycentricEpsilonMaps.carrierHomotopy_apply_val,
    ``HigherToposTheory.BarycentricEpsilonMaps.carrierHomotopy_support_subset]

-- BoundedMultiplicativeSeminorms (HTT 7.3.6.10 analytic prerequisite)
example : List Lean.Name :=
  [``HigherToposTheory.BoundedSpectrum.Control,
    ``HigherToposTheory.BoundedSpectrum.Control.pow_le,
    ``HigherToposTheory.BoundedSpectrum.Control.pow_le_all,
    ``HigherToposTheory.BoundedSpectrum.Laws,
    ``HigherToposTheory.BoundedSpectrum.Laws.mk_of_mul_one,
    ``HigherToposTheory.BoundedSpectrum.Laws.pow,
    ``HigherToposTheory.BoundedSpectrum.Laws.comp,
    ``HigherToposTheory.BoundedSpectrum.Bounded,
    ``HigherToposTheory.BoundedSpectrum.bounded_iff_dominated,
    ``HigherToposTheory.BoundedSpectrum.laws_closed,
    ``HigherToposTheory.BoundedSpectrum.locus,
    ``HigherToposTheory.BoundedSpectrum.locus_eq,
    ``HigherToposTheory.BoundedSpectrum.locus_compact,
    ``HigherToposTheory.BoundedSpectrum.Points,
    ``HigherToposTheory.BoundedSpectrum.compact_t2,
    ``HigherToposTheory.BoundedSpectrum.BoundedMap,
    ``HigherToposTheory.BoundedSpectrum.pull,
    ``HigherToposTheory.BoundedSpectrum.pull_apply,
    ``HigherToposTheory.BoundedSpectrum.boundedMap_id,
    ``HigherToposTheory.BoundedSpectrum.BoundedMap.comp,
    ``HigherToposTheory.BoundedSpectrum.pull_id,
    ``HigherToposTheory.BoundedSpectrum.pull_id_eq,
    ``HigherToposTheory.BoundedSpectrum.pull_comp,
    ``HigherToposTheory.BoundedSpectrum.pull_comp_eq,
    ``HigherToposTheory.BoundedSpectrum.power_cut,
    ``HigherToposTheory.BoundedSpectrum.sub_dist,
    ``HigherToposTheory.BoundedSpectrum.powerBounded_le_one,
    ``HigherToposTheory.BoundedSpectrum.continuous_of_bounded,
    ``HigherToposTheory.BoundedSpectrum.small_of_continuousAt,
    ``HigherToposTheory.BoundedSpectrum.dominated_of_continuousAt,
    ``HigherToposTheory.BoundedSpectrum.continuous_iff_bounded,
    ``HigherToposTheory.BoundedSpectrum.realPointLocus,
    ``HigherToposTheory.BoundedSpectrum.locus_eq_realPoint,
    ``HigherToposTheory.BoundedSpectrum.nnHom,
    ``HigherToposTheory.BoundedSpectrum.nn_ultra,
    ``HigherToposTheory.BoundedSpectrum.nn_continuous,
    ``HigherToposTheory.BoundedSpectrum.nn_le_one,
    ``HigherToposTheory.BoundedSpectrum.nn_comparisons,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.congr_value,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.existsUnique_faithful_descent,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.eq_of_same_residue,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.nil_eval,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.exists_eval_of_joint_nilpotence,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.finite_discrete_of_joint_nilpotence,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.hasCoveringDimLE_zero_of_joint_nilpotence,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.supportIdeal,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.supportIdeal_isPrime,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.supportPrime,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.eq_of_same_supportIdeal_finiteDimensional,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.supportPrime_injective_of_finiteDimensional,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.finite_discrete_of_finiteDimensional,
    ``HigherToposTheory.BoundedSpectrum.ResidueSupport.hasCoveringDimLE_zero_of_finiteDimensional,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.coord,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.Stage,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.evaluate,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.restrict,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.diagram,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.cone,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.isLimit,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.stageCompact,
    ``HigherToposTheory.BoundedSpectrum.FiniteImage.indexCofiltered,
    ``HigherToposTheory.BoundedSpectrum.clipped,
    ``HigherToposTheory.BoundedSpectrum.clipped_separates,
    ``HigherToposTheory.BoundedSpectrum.clippedIsLimit,
    ``HigherToposTheory.BoundedSpectrum.hasCoveringDimLE_of_clippedStages,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.chart,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.chartClosed,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.chartCompact,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.coordinates,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.coordinatesContinuous,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.coordinates_eq,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.clipped_range,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.chartImageCompact,
    ``HigherToposTheory.BoundedSpectrum.ThresholdCharts.hasCoveringDimLE_clipped_range,
    ``HigherToposTheory.BoundedSpectrum.diagonal,
    ``HigherToposTheory.BoundedSpectrum.productControl,
    ``HigherToposTheory.BoundedSpectrum.ProductPoints,
    ``HigherToposTheory.BoundedSpectrum.leftPoint,
    ``HigherToposTheory.BoundedSpectrum.rightPoint,
    ``HigherToposTheory.BoundedSpectrum.left_ne_right,
    ``HigherToposTheory.BoundedSpectrum.product_dichotomy,
    ``HigherToposTheory.BoundedSpectrum.product_homeo,
    ``HigherToposTheory.BoundedSpectrum.trivialValue,
    ``HigherToposTheory.BoundedSpectrum.trivialLaws]

-- TopologicalIntervalResolution (HTT Remark 1.2.7.1)
example : List Lean.Name :=
  [``HigherToposTheory.TopologicalCategory.IntervalResolution.intervalResolution,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.commutingSquare,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.walkingArrow,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.projection,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.longHomHomeo,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.compactSpace_resolutionHom,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.t2Space_resolutionHom,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.cgProduct_resolutionHom_topology_eq,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.homProj_homotopyEquiv,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.homProj_isWeakHomotopyEquivalence,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.homProj_lifts_homotopies,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.homProj_hasLiftingProperty_diskBoundary,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.cgProj_hasLiftingProperty_boundary,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.cgProj_trivialFibration_singular,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.projection_isGeometricEquivalence,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.commutingSquareIsProduct,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.noSection,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.walkingArrow_lifts,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.objectLLP_iff_initial,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.cofibrant_not_product,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.acyclicSerreRight_product_obstruction,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.quillenTrivialFibrations_eq_rlp,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.quillenTrivialFibrations_objHomOnto,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.quillenTrivialFibrations_isGeometricEquivalence,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.quillen_product_obstruction,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.quillen_hasLiftingProperty_obstruction,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.noStrictTransformation,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.onlyProjectedTransformation,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.postcompTransformation_not_surjective,
    ``HigherToposTheory.TopologicalCategory.IntervalResolution.commutingPath]

-- StablyFreeFromFreeComplex
example : List Lean.Name :=
  [``HigherToposTheory.ParityContraction.flip,
    ``HigherToposTheory.ParityContraction.unflip,
    ``HigherToposTheory.ParityContraction.contractibleEquiv,
    ``HigherToposTheory.ParityContraction.retractEquiv,
    ``HigherToposTheory.ParityContraction.gradedFoldEquiv,
    ``HigherToposTheory.ParityContraction.evenOddFoldEquiv,
    ``HigherToposTheory.ParityContraction.boundedCoordinatePresentation,
    ``HigherToposTheory.ParityContraction.isStablyFree_of_boundedCoordinate,
    ``HigherToposTheory.chainComplexEvenOddEquiv,
    ``HigherToposTheory.stableFreePresentation_of_homotopyEquiv_single,
    ``HigherToposTheory.stableFreePresentation_of_homotopyEquiv_single_of_bounds,
    ``HigherToposTheory.isStablyFree_of_homotopyEquiv_single,
    ``HigherToposTheory.isStablyFree_of_homotopyEquiv_single_of_bounds,
    ``HigherToposTheory.isEmpty_homotopyEquiv_single_of_not_isStablyFree]

-- CompactMetricTowerRealization (metrizable correction to HTT Remark 7.2.3.3)
example : List Lean.Name :=
  [``HigherToposTheory.CompactMetricTower.hasCoveringDimLE_iff_hasMeshApproximations,
    ``HigherToposTheory.CompactMetricTower.arbitrary_controlled_bond,
    ``HigherToposTheory.CompactMetricTower.realize_controlled_tower,
    ``HigherToposTheory.CompactMetricTower.realize_of_one_step,
    ``HigherToposTheory.CompactMetricTower.threads_universal,
    ``HigherToposTheory.CompactMetricTower.compact_metric_dimension_presentation,
    ``HigherToposTheory.CompactMetricTower.diagram,
    ``HigherToposTheory.CompactMetricTower.cone,
    ``HigherToposTheory.CompactMetricTower.isLimit,
    ``HigherToposTheory.CompactMetricTower.compact_metric_isLimit]

-- PolyhedralCoveringDimension
example : List Lean.Name :=
  [``hasCoveringDimLE_of_isCompact_fin_real,
    ``hasCoveringDimLE_Icc_fin_real,
    ``hasCoveringDimLE_of_pairwise_disjoint_open_cover,
    ``hasCoveringDimLE_fin_real,
    ``coveringDim_fin_real_le,
    ``hasCoveringDimLE_of_isClosed_fin_real,
    ``stdSimplexFace,
    ``stdSimplexComplex,
    ``stdSimplexComplex_eq_biUnion,
    ``isClosed_stdSimplexFace,
    ``isClosed_stdSimplexComplex,
    ``isCompact_univ_stdSimplex_fin,
    ``isCompact_stdSimplexFace,
    ``isCompact_stdSimplexComplex,
    ``compactSpace_stdSimplexComplex,
    ``t2Space_stdSimplexComplex,
    ``hasCoveringDimLE_stdSimplexFace,
    ``hasCoveringDimLE_stdSimplexComplex,
    ``coveringDim_stdSimplexComplex_le,
    ``hasCoveringDimLE_of_homeomorph_stdSimplexComplex,
    ``hasCoveringDimLE_of_isCofilteredLimit_polyhedral]

-- SheafifiedChartMatching & SheafifiedChartExtensions (HTT Counterexample 6.5.4.8 prerequisite)
example : List Lean.Name := [
  ``HCFMatching.Charts,
  ``HCFMatching.raw,
  ``HCFMatching.loc,
  ``HCFMatching.includeRaw,
  ``HCFMatching.simultaneous,
  ``HCFMatching.locally_raw,
  ``HCFMatching.transfer,
  ``HCFMatching.matching_iff,
  ``HCFMatching.glue_sections,
  ``HCFMatching.etaleEquiv,
  ``HCFMatching.coproductOver,
  ``HCFMatching.labelSet,
  ``HCFMatching.atlas,
  ``HCFMatching.fill,
  ``HCFMatching.fill_comm,
  ``HCFMatching.atlas_raw_matching,
  ``HCFMatching.atlas_sheaf_matching,
  ``HCFMatching.basis_matching,
  ``HCFMatching.site_boundary,
  ``HCFMatching.CoverGluing,
  ``HCFMatching.level_sheaf,
  ``HCFMatching.sheafCoproduct,
  ``HCFMatching.sheafIsColimit,
  ``HCFMatching.coverGluing_iff_isSheaf,
  ``HCFMatching.shEquivTopCatSheaf,
  ``HCFMatching.topCatLevel_isSheaf,
  ``HCFMatching.topCatSheafIsColimit,
  ``HCFMatching.locOpens,
  ``HCFMatching.hasLocalBoundaryFillers_locOpens,
  ``HCFMatching.isLocallyConnective_locOpens,
  ``HCFMatching.exists_local_extension_locOpens]

-- StronglySaturatedClasses (HTT Definition 5.5.4.5)
example : List Lean.Name :=
  [``HigherToposTheory.StronglySaturatedClasses.squareTopEdge,
    ``HigherToposTheory.StronglySaturatedClasses.squareBottomEdge,
    ``HigherToposTheory.StronglySaturatedClasses.squareLeftEdge,
    ``HigherToposTheory.StronglySaturatedClasses.squareRightEdge,
    ``HigherToposTheory.StronglySaturatedClasses.IsStableUnderPushouts,
    ``HigherToposTheory.StronglySaturatedClasses.arrowObjectProperty,
    ``HigherToposTheory.StronglySaturatedClasses.arrowFullSubcategory,
    ``HigherToposTheory.StronglySaturatedClasses.HasTwoOfThree,
    ``HigherToposTheory.StronglySaturatedClasses.IsStronglySaturatedClass,
    ``HigherToposTheory.StronglySaturatedClasses.isColimitDiagram_arrowCoherentPushoutSquare_iff,
    ``HigherToposTheory.StronglySaturatedClasses.isPushoutSquare_braiding_iff,
    ``HigherToposTheory.StronglySaturatedClasses.isStableUnderPushouts_iff_left_right,
    ``HigherToposTheory.StronglySaturatedClasses.isStableUnderPushouts_iff_arrowCoherentPushoutSquare,
    ``HigherToposTheory.StronglySaturatedClasses.isStableUnderSmallColimits_arrowObjectProperty_iff,
    ``HigherToposTheory.StronglySaturatedClasses.isStronglySaturatedClass_iff_localEquivalences,
    ``HigherToposTheory.StronglySaturatedClasses.IsStronglySaturatedClass.mem_of_isEquivalenceEdge,
    ``HigherToposTheory.StronglySaturatedClasses.isLeast_isStronglySaturatedClass_equivalences,
    ``HigherToposTheory.StronglySaturatedClasses.isStronglySaturatedClass_isLocalEquivalence]

-- FiniteCWSimplicialModels (HTT 1.2.14.2)
example : List Lean.Name :=
  [``HigherToposTheory.realizationCW,
    ``HigherToposTheory.realizationCWCellsEquiv,
    ``HigherToposTheory.finite_realizationCWCells,
    ``HigherToposTheory.AttachmentHomotopy.homotopic_attachment,
    ``HigherToposTheory.AttachmentHomotopy.changeSkeleton,
    ``HigherToposTheory.AttachmentHomotopy.replace_cell,
    ``HigherToposTheory.FinitePosetAttachment.explicit_square,
    ``HigherToposTheory.FinitePosetAttachment.realized_square,
    ``HigherToposTheory.FinitePosetAttachment.realizeRetraction,
    ``HigherToposTheory.PosetRealizationGeometry.nerveHomeo,
    ``HigherToposTheory.PosetRealizationGeometry.ConePair.nerveDisk,
    ``HigherToposTheory.FiniteSimplicialApproximation.Layers.nerveBaryHomeo,
    ``HigherToposTheory.FiniteSimplicialApproximation.Mesh.finite_nerve_approximation,
    ``HigherToposTheory.FiniteCellAssembly.attach_continuous,
    ``HigherToposTheory.FiniteCellAssembly.FiniteFamily.serialHomeo,
    ``HigherToposTheory.FiniteCellAssembly.model_presentation,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_poset_model_of_classicalCW,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_simplicialModel_of_classicalCW,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_poset_model_of_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_simplicialModel_of_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.homotopyEquiv_finite_realization_iff_finite_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_of_homotopyEquiv,
    ``HigherToposTheory.FiniteCWSimplicialModels.simplicialGeometricWeakEquivalences_sSetTopAdj_unit,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_geometricWeakEquivalence_toSSet_of_classicalCW,
    ``HigherToposTheory.FiniteCWSimplicialModels.exists_finite_geometricWeakEquivalence_toSSet_of_cwComplex,
    ``HigherToposTheory.FiniteCWSimplicialModels.FiniteGraph.originalGraph_finiteModel]

-- OppositeDiagramNotation (HTT Notation 3.2.5.9)
example : List Lean.Name :=
  [``HigherToposTheory.oppositeSimplicialDiagram,
    ``HigherToposTheory.oppositeSimplicialDiagram_obj,
    ``HigherToposTheory.oppositeSimplicialDiagram_map,
    ``HigherToposTheory.oppositeSimplicialDiagramFunctor,
    ``HigherToposTheory.oppositeSimplicialDiagramOpOpIso,
    ``HigherToposTheory.oppositeSimplicialDiagramFunctorCompIso,
    ``HigherToposTheory.oppositeSimplicialDiagramEquivalence,
    ``HigherToposTheory.oppositeMarkedDiagram,
    ``HigherToposTheory.oppositeMarkedDiagram_obj,
    ``HigherToposTheory.oppositeMarkedDiagram_map,
    ``HigherToposTheory.oppositeMarkedDiagramFunctor,
    ``HigherToposTheory.oppositeMarkedDiagramOpOpIso,
    ``HigherToposTheory.oppositeMarkedDiagramFunctorCompIso,
    ``HigherToposTheory.oppositeMarkedDiagramEquivalence,
    ``HigherToposTheory.oppositeMarkedDiagram_comp_forget,
    ``HigherToposTheory.oppositeMarkedDiagramForgetIso,
    ``HigherToposTheory.oppositeMarkedDiagramFunctorForgetIso,
    ``HigherToposTheory.MarkedSSet.flatOppositeNatIso,
    ``HigherToposTheory.MarkedSSet.sharpOppositeNatIso,
    ``HigherToposTheory.oppositeMarkedDiagramFlatIso,
    ``HigherToposTheory.oppositeMarkedDiagramFunctorFlatIso,
    ``HigherToposTheory.oppositeMarkedDiagramSharpIso,
    ``HigherToposTheory.oppositeMarkedDiagramFunctorSharpIso,
    ``HigherToposTheory.isCocartesianFibration_op,
    ``HigherToposTheory.MarkedSSet.naturalToPointOppositeIso,
    ``HigherToposTheory.MarkedSSet.naturalCocartesianOppositeIso,
    ``HigherToposTheory.MarkedSSet.naturalOppositeIso,
    ``HigherToposTheory.naturalQuasicategoryDiagram,
    ``HigherToposTheory.oppositeMarkedDiagramNaturalQuasicategoryIso,
    ``HigherToposTheory.naturalCartesianDiagram,
    ``HigherToposTheory.naturalCocartesianDiagram,
    ``HigherToposTheory.oppositeMarkedDiagramNaturalCartesianIso,
    ``HigherToposTheory.oppositeMarkedDiagramNaturalCocartesianIso]

-- DyadicGroupoidTower (HTT Example 7.1.6.9(1))
example : List Lean.Name :=
  [``HigherToposTheory.DyadicTower.stageEquivalence,
    ``HigherToposTheory.DyadicTower.original_one_object,
    ``HigherToposTheory.DyadicTower.base_square,
    ``HigherToposTheory.DyadicTower.lift_bond,
    ``HigherToposTheory.DyadicTower.lift_bond_target,
    ``HigherToposTheory.DyadicTower.tower_square,
    ``HigherToposTheory.DyadicTower.atStage_naturality,
    ``HigherToposTheory.DyadicTower.finitePrefixCoord_bond,
    ``HigherToposTheory.DyadicTower.exists_finitePrefix_hom,
    ``HigherToposTheory.DyadicTower.iso_every_stage,
    ``HigherToposTheory.DyadicTower.not_hom,
    ``HigherToposTheory.DyadicTower.not_iso,
    ``HigherToposTheory.DyadicTower.liftTower_eval,
    ``HigherToposTheory.DyadicTower.joint,
    ``HigherToposTheory.DyadicTower.existsUnique_lift,
    ``HigherToposTheory.DyadicTower.simplex_existsUnique,
    ``HigherToposTheory.DyadicTower.nerve_component_iff,
    ``HigherToposTheory.DyadicTower.stage_connected,
    ``HigherToposTheory.DyadicTower.comparison_not_injective,
    ``HigherToposTheory.DyadicTower.components_limit_singleton]

-- GrothendieckSiteSheaves (HTT Definition 6.2.2.6)
example : List Lean.Name :=
  [``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap,
    ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_obj_mk,
    ``HigherToposTheory.GrothendieckSiteSheaves.correspondsToSieve_iff_sieveOfMap_eq,
    ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_eq_of_over_iso,
    ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow,
    ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_yonedaArrow_const,
    ``HigherToposTheory.GrothendieckSiteSheaves.isMonomorphism_yonedaArrow_const,
    ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow_const,
    ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_isMonomorphism_of_sieveOfMap_top,
    ``HigherToposTheory.GrothendieckSiteSheaves.supportSieve_of_sieveOfMap,
    ``HigherToposTheory.GrothendieckSiteSheaves.subterminalPresheafClassesEquivSieve_of_sieveOfMap,
    ``HigherToposTheory.GrothendieckSiteSheaves.mem_coveringSubobjectMaps_iff_sieveOfMap,
    ``HigherToposTheory.GrothendieckSiteSheaves.yonedaArrow_const_mem_coveringSubobjectMaps,
    ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf,
    ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition,
    ``HigherToposTheory.GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf,
    ``HigherToposTheory.GrothendieckSiteSheaves.quasicategory_sheavesOnSite,
    ``HigherToposTheory.GrothendieckSiteSheaves.isFullyFaithful_sheavesOnSite_ι,
    ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_of_iso,
    ``HigherToposTheory.GrothendieckSiteSheaves.mem_sheavesOnSite_iff_of_iso,
    ``HigherToposTheory.GrothendieckSiteSheaves.coveringSubobjectMaps_mono,
    ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf.of_le,
    ``HigherToposTheory.GrothendieckSiteSheaves.sheavesOnSite_antitone,
    ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_ofSieve_top,
    ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_mem_coveringSubobjectMaps_trivial,
    ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_trivial,
    ``HigherToposTheory.GrothendieckSiteSheaves.sheavesOnSite_trivial,
    ``HigherToposTheory.GrothendieckSiteSheaves.isIso_sheavesOnSite_trivial_ι]

-- SplitHomotopyIdempotents (HTT 4.4.5.1 positive-case prerequisite)
example : List Lean.Name :=
  [``HigherToposTheory.SplitHomotopyIdempotents.harmonic,
    ``HigherToposTheory.SplitHomotopyIdempotents.d_harmonic,
    ``HigherToposTheory.SplitHomotopyIdempotents.harmonic_d,
    ``HigherToposTheory.SplitHomotopyIdempotents.harmonic_harmonic,
    ``HigherToposTheory.SplitHomotopyIdempotents.id_homotopy,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictify,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictify_idem,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictify_homotopic,
    ``HigherToposTheory.SplitHomotopyIdempotents.d_inc,
    ``HigherToposTheory.SplitHomotopyIdempotents.ret_d,
    ``HigherToposTheory.SplitHomotopyIdempotents.ret_inc,
    ``HigherToposTheory.SplitHomotopyIdempotents.image_subsingleton,
    ``HigherToposTheory.SplitHomotopyIdempotents.image_finite_coords,
    ``HigherToposTheory.SplitHomotopyIdempotents.image_moduleFinite,
    ``HigherToposTheory.SplitHomotopyIdempotents.innerInverse_from_range,
    ``HigherToposTheory.SplitHomotopyIdempotents.exists_innerInverse_of_divisionRing,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictifyHom,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictifyHom_idem,
    ``HigherToposTheory.SplitHomotopyIdempotents.strictifyHomotopy,
    ``HigherToposTheory.SplitHomotopyIdempotents.imageComplex,
    ``HigherToposTheory.SplitHomotopyIdempotents.imageInc_comp_imageRet,
    ``HigherToposTheory.SplitHomotopyIdempotents.homotopyCategory_splitting,
    ``HigherToposTheory.SplitHomotopyIdempotents.exists_zeroDifferential_splitting_of_divisionRing,
    ``HigherToposTheory.SplitHomotopyIdempotents.zeroDifferential_homotopy_necessary,
    ``HigherToposTheory.SplitHomotopyIdempotents.zeroDifferential_id_obstruction,
    ``HigherToposTheory.SplitHomotopyIdempotents.no_innerInverse_twice,
    ``HigherToposTheory.SplitHomotopyIdempotents.no_zeroDifferential_homotopyRetract_twice]

-- CompactlyGeneratedBaseChange (HTT Remark 7.1.5.4)
example : List Lean.Name :=
  [``HigherToposTheory.CompactlyGeneratedBaseChange.eq_of_comp_puncturedIntervalIncl,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.epi_cgPuncturedIntervalIncl,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.isPushout_cgPuncturedIntervalSlice,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.isPullback_cgEmpty_cgPuncturedIntervalIncl,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.isPullback_cgPoint_id,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_isPushout_cgEmptyToPointSlice,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.endpointFiberFunctor,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.isPullback_endpointFiberFunctor,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.endpointFiberFunctor_map_proj,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_isPushout_endpointFiberFunctor_puncturedInterval,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_preservesColimit_endpointFiberFunctor,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_isLeftAdjoint_endpointFiberFunctor,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.isoEndpointFiberFunctor_of_isPullback,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_preservesColimit_of_isPullback,
    ``HigherToposTheory.CompactlyGeneratedBaseChange.not_isLeftAdjoint_of_isPullback]

-- AlexandrovCrownMonodromy (HTT Remark 7.1.0.2)
example : List Lean.Name :=
  [``HigherToposTheory.AlexandrovCrown.P,
    ``HigherToposTheory.AlexandrovCrown.principal_minimal,
    ``HigherToposTheory.AlexandrovCrown.principal_basis,
    ``HigherToposTheory.AlexandrovCrown.cover_principal,
    ``HigherToposTheory.AlexandrovCrown.comparable_equal,
    ``HigherToposTheory.AlexandrovCrown.every_map_constant,
    ``HigherToposTheory.AlexandrovCrown.not_T1,
    ``HigherToposTheory.AlexandrovCrown.B,
    ``HigherToposTheory.AlexandrovCrown.system,
    ``HigherToposTheory.AlexandrovCrown.parity,
    ``HigherToposTheory.AlexandrovCrown.norm,
    ``HigherToposTheory.AlexandrovCrown.norm_parity,
    ``HigherToposTheory.AlexandrovCrown.normIso,
    ``HigherToposTheory.AlexandrovCrown.norm_hom_eq,
    ``HigherToposTheory.AlexandrovCrown.parity_naturality,
    ``HigherToposTheory.AlexandrovCrown.iso_iff,
    ``HigherToposTheory.AlexandrovCrown.components,
    ``HigherToposTheory.AlexandrovCrown.all_homotopic,
    ``HigherToposTheory.AlexandrovCrown.homotopy_classes_subsingleton,
    ``HigherToposTheory.AlexandrovCrown.comparison_not_surjective,
    ``HigherToposTheory.AlexandrovCrown.Sections,
    ``HigherToposTheory.AlexandrovCrown.unique_gluing,
    ``HigherToposTheory.AlexandrovCrown.two_chart_cover,
    ``HigherToposTheory.AlexandrovCrown.chart_overlap,
    ``HigherToposTheory.AlexandrovCrown.localTrivial,
    ``HigherToposTheory.AlexandrovCrown.twisted_no_global,
    ``HigherToposTheory.AlexandrovCrown.untwisted_global,
    ``HigherToposTheory.AlexandrovCrown.principal_sheets_distinct,
    ``HigherToposTheory.AlexandrovCrown.chart,
    ``HigherToposTheory.AlexandrovCrown.chart_natural]

-- LargeCorepresentedFunctor (HTT Remark 5.1.6.1)
example : List Lean.Name :=
  [``HigherToposTheory.printedYonedaEmbedding,
    ``HigherToposTheory.printedYonedaEvaluationVertex,
    ``HigherToposTheory.printedYonedaEvaluationLabel,
    ``HigherToposTheory.printedYonedaEmbedding_evaluation,
    ``HigherToposTheory.printedYonedaRightMappingFamily_evaluation,
    ``HigherToposTheory.printedYonedaEvaluationLabel_obj,
    ``HigherToposTheory.ordinaryNerveRightMappingSpace,
    ``HigherToposTheory.ordinaryNerveHomConstant,
    ``HigherToposTheory.ordinaryNerveRightMappingIso,
    ``HigherToposTheory.IsEssentiallySmallSpace,
    ``HigherToposTheory.not_quasicategory_horn_two_one]

-- OpposedUnstraighteningQuillen (HTT Remark 3.2.5.1)
example : List Lean.Name :=
  [``HigherToposTheory.RelativeNerve.straighteningDiagram,
    ``HigherToposTheory.RelativeNerve.unstraighteningDiagram,
    ``HigherToposTheory.RelativeNerve.straighteningDiagramAdjunction,
    ``HigherToposTheory.RelativeNerve.unstraighteningDiagramOppositeIso,
    ``HigherToposTheory.RelativeNerve.unstraighteningDiagramLeftIso,
    ``HigherToposTheory.RelativeNerve.isQuillenAdjunction_straighteningDiagram,
    ``HigherToposTheory.RelativeNerve.exists_straighteningDiagramQuillenAdjunction,
    ``HigherToposTheory.RelativeNerve.relativeNerveToUnstraighteningDiagram,
    ``HigherToposTheory.RelativeNerve.oppositeOver_map_relativeNerveToUnstraighteningDiagram,
    ``HigherToposTheory.RelativeNerve.relativeNerveToUnstraighteningDiagram_cocartesianEquivalence,
    ``HigherToposTheory.RelativeNerve.relativeNerveToUnstraighteningDiagram_cocartesianEquivalence_of_isFibrant]

-- EssentiallySmallInfinityCategories (HTT Definition 5.4.1.3)
example : List Lean.Name :=
  [``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.HasKappaSmallPresentation,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallySmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall.hasKappaSmallPresentation,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_isKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasKappaSmallPresentation_of_isKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_finite,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall.mono,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.HasKappaSmallPresentation.mono,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_lift_iff,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasKappaSmallPresentation_lift_iff,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall.of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallyKappaSmall.of_categoricalEquivalence_symm,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_iff_of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_iff_of_iso,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.HasKappaSmallPresentation.of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasKappaSmallPresentation_iff_of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasKappaSmallPresentation_iff_of_iso,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_iff_hasKappaSmallPresentation,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isKappaSmall_of_isMinimalQuasicategory,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_iff_isKappaSmall_minimalModel,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_iff_forall_minimalModel,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_of_isEssentiallyKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_of_isKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_of_finite,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_exists_isRegular,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_exists_isEssentiallyKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_exists_isRegular_presentation,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_isEssentiallySmallQuasicategory,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.IsEssentiallySmall.of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_of_categoricalEquivalence,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_iff_of_iso,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.locallySmall_iff_fullSubcategory_isEssentiallySmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_of_cartesianFibration,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_of_cartesianFibration,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasCardinalLT_isomorphismClasses_of_isEssentiallyKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.small_isomorphismClasses_of_isEssentiallySmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasCardinalLT_hom_homotopyCategory_of_isEssentiallyKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasKappaSmallPresentation_freeEndomorphismNerve_aleph0,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isEssentiallyKappaSmall_freeEndomorphismNerve_aleph0,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_freeEndomorphismNerve,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.rlp_monomorphisms_terminal_nerve_codiscrete,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isCategoricalEquivalence_const_nerve_codiscrete,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallyKappaSmall_nerve_codiscrete,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.isEssentiallySmall_nerve_codiscrete,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isKappaSmall_nerve_codiscrete_of_not_hasCardinalLT,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.exists_isEssentiallyKappaSmall_not_isKappaSmall,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.hasCardinalLT_of_isEssentiallyKappaSmall_nerve_discrete,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isEssentiallyKappaSmall_nerve_discrete_of_not_hasCardinalLT,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isEssentiallyKappaSmall_nerve_discrete_out,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isEssentiallySmall_nerve_discrete_of_not_small,
    ``HigherToposTheory.EssentiallySmallInfinityCategories.not_isEssentiallySmall_nerve_discrete_type]

-- TerminalExtension (HTT Remark A.1.2.1)
example : List Lean.Name :=
  [``HigherToposTheory.TerminalExtension.HasExtensionProperty,
    ``HigherToposTheory.TerminalExtension.hasExtensionProperty_iff_surjective_precomp,
    ``HigherToposTheory.TerminalExtension.liftEquivExtension,
    ``HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_hasExtensionProperty,
    ``HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_surjective_precomp,
    ``HigherToposTheory.TerminalExtension.hasLiftingProperty_iff_of_isTerminal]

-- SignLocalSystemBands (HTT 7.2.2.22-23, Hub #3855)
example : List Lean.Name :=
  [``HigherToposTheory.SignLocalSystemBands.Base,
    ``HigherToposTheory.SignLocalSystemBands.Integers,
    ``HigherToposTheory.SignLocalSystemBands.sign,
    ``HigherToposTheory.SignLocalSystemBands.sign_xor,
    ``HigherToposTheory.SignLocalSystemBands.sign_faithful,
    ``HigherToposTheory.SignLocalSystemBands.localSystem,
    ``HigherToposTheory.SignLocalSystemBands.all_automorphisms,
    ``HigherToposTheory.SignLocalSystemBands.Lift,
    ``HigherToposTheory.SignLocalSystemBands.LiftHom,
    ``HigherToposTheory.SignLocalSystemBands.projection,
    ``HigherToposTheory.SignLocalSystemBands.transport,
    ``HigherToposTheory.SignLocalSystemBands.covered,
    ``HigherToposTheory.SignLocalSystemBands.prior_to_pi_zero,
    ``HigherToposTheory.SignLocalSystemBands.fixed_loop_iff,
    ``HigherToposTheory.SignLocalSystemBands.unique_lift_arrow,
    ``HigherToposTheory.SignLocalSystemBands.projection_isStronglyCartesian,
    ``HigherToposTheory.SignLocalSystemBands.projection_isFibered,
    ``HigherToposTheory.SignLocalSystemBands.flip,
    ``HigherToposTheory.SignLocalSystemBands.flip_not_id,
    ``HigherToposTheory.SignLocalSystemBands.pre,
    ``HigherToposTheory.SignLocalSystemBands.pre_flip,
    ``HigherToposTheory.SignLocalSystemBands.pre_id,
    ``HigherToposTheory.SignLocalSystemBands.pre_bijective,
    ``HigherToposTheory.SignLocalSystemBands.preFunctor,
    ``HigherToposTheory.SignLocalSystemBands.component,
    ``HigherToposTheory.SignLocalSystemBands.mapπ₀_preFunctor_component,
    ``HigherToposTheory.SignLocalSystemBands.components_eq,
    ``HigherToposTheory.SignLocalSystemBands.components_subsingleton,
    ``HigherToposTheory.SignLocalSystemBands.vertical_cancellation_fails,
    ``HigherToposTheory.SignLocalSystemBands.not_unique_vertical_factorization,
    ``HigherToposTheory.SignLocalSystemBands.not_unique_any_class,
    ``HigherToposTheory.SignLocalSystemBands.strict_fiber_has_two_points,
    ``HigherToposTheory.SignLocalSystemBands.ArrowBase,
    ``HigherToposTheory.SignLocalSystemBands.ArrowBaseHom,
    ``HigherToposTheory.SignLocalSystemBands.baseArrow,
    ``HigherToposTheory.SignLocalSystemBands.HomotopyTotal,
    ``HigherToposTheory.SignLocalSystemBands.HomotopyTotalHom,
    ``HigherToposTheory.SignLocalSystemBands.homotopyProjection,
    ``HigherToposTheory.SignLocalSystemBands.not_isCartesian_homotopyProjection,
    ``HigherToposTheory.SignLocalSystemBands.not_isStronglyCartesian_homotopyProjection,
    ``HigherToposTheory.SignLocalSystemBands.not_isPreFibered_homotopyProjection,
    ``HigherToposTheory.SignLocalSystemBands.not_isFibered_homotopyProjection]

-- ReedyGoodFiltrations (HTT Notation A.2.9.11)
example : List Lean.Name :=
  [``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlier,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stageCat,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlierCat,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlier_eq_iSup,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.adjoined,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.adjoined_not_mem_earlier,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mem_stage_iff,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mem_earlier_of_reedyStrictClosure_adjoined,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.adjoined_unique,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.existsUnique_adjoined,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlier_le_stage,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stage_mono,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlier_mono,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlierToStage,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stageTransition,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.adjoinedEquiv,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stageIndex,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mem_stage_iff_stageIndex_le,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mem_earlier_iff_stageIndex_lt,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stageIndex_strictMono,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.stage_downward_closed,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.earlier_downward_closed,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mkOfExists,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.mkOfOneStep,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.ofOrdinalStages,
    ``HigherToposTheory.ReedyGoodFiltrations.wellFounded_reedyStep_iff_nonempty_goodFiltration,
    ``HigherToposTheory.ReedyGoodFiltrations.exists_goodFiltration,
    ``HigherToposTheory.ReedyGoodFiltrations.toReedyCategoryGoodFiltration,
    ``HigherToposTheory.ReedyGoodFiltrations.ofReedyCategoryGoodFiltration,
    ``HigherToposTheory.ReedyGoodFiltrations.goodFiltrationEquiv,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.orthogonalFactorizationSystem_stage,
    ``HigherToposTheory.ReedyGoodFiltrations.GoodFiltration.orthogonalFactorizationSystem_earlier]

-- PresentableFibrations (HTT Definition 5.5.3.2)
example : List Lean.Name :=
  [``HigherToposTheory.PresentableFibrations.strictFiber,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.innerFibration,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.fiberQuasicategory,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.fiberPresentable_point,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_forall_point,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_toPoint_iff,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_fst_of_presentable,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_snd_of_presentable,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.of_isPullback,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.pullback,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_arrowIso,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_iso_over,
    ``HigherToposTheory.PresentableFibrations.isCocartesianFibration_iff_of_categoricalEquivalences_over,
    ``HigherToposTheory.PresentableFibrations.isCartesianFibration_iff_of_categoricalEquivalences_over,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_categoricalEquivalences_over_of_cartesian,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_categoricalEquivalences_over_of_cocartesian,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_fiberwise_categoricalEquivalences,
    ``HigherToposTheory.PresentableFibrations.isCartesianFibration_iff_exists_rightAdjoint,
    ``HigherToposTheory.PresentableFibrations.isCartesianFibration_iff_forall_isCartesianFibration_pullback,
    ``HigherToposTheory.PresentableFibrations.isCartesianFibration_iff_forall_associatedLeft_hasRightAdjoint,
    ``HigherToposTheory.PresentableFibrations.isCartesianFibration_iff_forall_exists_associatedLeft_hasRightAdjoint,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_cartesian_associatedRight_hasLeftAdjoint,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_cartesian_exists_quasicategoryAdjunction,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_cocartesian_associatedLeft_hasRightAdjoint,
    ``HigherToposTheory.PresentableFibrations.isPresentableFibration_iff_of_cocartesian_exists_quasicategoryAdjunction,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.exists_edge_adjointPair,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.associatedLeft_preservesColimits,
    ``HigherToposTheory.PresentableFibrations.IsPresentableFibration.associatedRight_preservesLimits]

-- MarkedCartesianExcellentModel
example : List Lean.Name :=
  [``HigherToposTheory.MarkedCartesianExcellentModel.changeBaseWalkingIsomorphismIso,
    ``HigherToposTheory.MarkedCartesianExcellentModel.changeBaseWalkingArrowIso,
    ``HigherToposTheory.MarkedCartesianExcellentModel.changeBaseWalkingArrowIso_inv_comp_walkingArrowToIsomorphism,
    ``HigherToposTheory.MarkedCartesianExcellentModel.invertibilityHypothesis_of_monoidal_isQuillenAdjunction,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isSmall_cofibrationGenerators,
    ``HigherToposTheory.MarkedCartesianExcellentModel.cofibrations_eq_monomorphisms,
    ``HigherToposTheory.MarkedCartesianExcellentModel.exists_absoluteCartesianModelCategory,
    ``HigherToposTheory.MarkedCartesianExcellentModel.absoluteCartesianModelCategory,
    ``HigherToposTheory.MarkedCartesianExcellentModel.absoluteCartesianModelCategory_cofibrations,
    ``HigherToposTheory.MarkedCartesianExcellentModel.absoluteCartesianModelCategory_weakEquivalences,
    ``HigherToposTheory.MarkedCartesianExcellentModel.absoluteCartesianModelCategory_exists_trivialCofibrationGenerators,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isStableUnderFilteredColimits_absoluteCartesianEquivalences,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isLeftQuillenBifunctor_tensor_markedCartesian,
    ``HigherToposTheory.MarkedCartesianExcellentModel.allCofibrant_markedCartesian,
    ``HigherToposTheory.MarkedCartesianExcellentModel.sharpMonoidal,
    ``HigherToposTheory.MarkedCartesianExcellentModel.sharpCoreAdjunction_isQuillenAdjunction,
    ``HigherToposTheory.MarkedCartesianExcellentModel.exists_trivialCofibrationGenerators_of_classes,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isMonoidal_weakEquivalences_markedCartesian,
    ``HigherToposTheory.MarkedCartesianExcellentModel.invertibilityHypothesis_markedCartesian,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isExcellentModelCategory_markedCartesian_of_classes,
    ``HigherToposTheory.MarkedCartesianExcellentModel.isExcellentModelCategory_markedCartesian]

-- NToposGeometricMorphisms (HTT Definition 6.4.5.1)
example : List Lean.Name :=
  [ ``HigherToposTheory.NToposGeometricMorphisms.IsTopos,
    ``HigherToposTheory.NToposGeometricMorphisms.isTopos_coe_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.isTopos_top_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.IsTopos.quasicategory,
    ``HigherToposTheory.NToposGeometricMorphisms.IsTopos.admitsFiniteColimits_op,
    ``HigherToposTheory.NToposGeometricMorphisms.IsTopos.of_categoricalEquivalences,
    ``HigherToposTheory.NToposGeometricMorphisms.isTopos_iff_of_categoricalEquivalences,
    ``HigherToposTheory.NToposGeometricMorphisms.IsGeometricMorphism,
    ``HigherToposTheory.NToposGeometricMorphisms.funGeometric,
    ``HigherToposTheory.NToposGeometricMorphisms.funGeometric_eq_closedComplementSubtopos,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism.isGeometricMorphism,
    ``HigherToposTheory.NToposGeometricMorphisms.exists_nToposGeometricMorphism_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism.toGeometricMorphism,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism.ofGeometricMorphism,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricMorphism_id,
    ``HigherToposTheory.NToposGeometricMorphisms.IsGeometricMorphism.comp,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricMorphism_of_categoricalEquivalences,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricMorphism_iff_of_areHomotopic,
    ``HigherToposTheory.NToposGeometricMorphisms.not_isGeometricMorphism_of_not_isLeftExact,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism.id,
    ``HigherToposTheory.NToposGeometricMorphisms.NToposGeometricMorphism.comp,
    ``HigherToposTheory.NToposGeometricMorphisms.functorOfVertex_functionSpaceVertexEquiv,
    ``HigherToposTheory.NToposGeometricMorphisms.functionSpaceVertexEquiv_functorOfVertex,
    ``HigherToposTheory.NToposGeometricMorphisms.mem_funGeometric_obj_zero_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.functionSpaceVertexEquiv_mem_funGeometric_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.funGeometric_quasicategory,
    ``HigherToposTheory.NToposGeometricMorphisms.funGeometric_ι_isFullyFaithful,
    ``HigherToposTheory.NToposGeometricMorphisms.funGeometric_pullbackIso,
    ``HigherToposTheory.NToposGeometricMorphisms.isClosedUnderIsomorphisms_funGeometric_property,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeToCoherentNerveEdge,
    ``HigherToposTheory.NToposGeometricMorphisms.coherentNerveEdgeToEdge,
    ``HigherToposTheory.NToposGeometricMorphisms.catEdgeEquiv,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeFunctor,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeFunctor_symm,
    ``HigherToposTheory.NToposGeometricMorphisms.areHomotopic_edgeFunctor_comp,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeFunctor_id,
    ``HigherToposTheory.NToposGeometricMorphisms.areHomotopic_edgeFunctor_id,
    ``HigherToposTheory.NToposGeometricMorphisms.areHomotopic_edgeFunctor_of_homMk_eq,
    ``HigherToposTheory.NToposGeometricMorphisms.categoricalEquivalences_edgeFunctor_of_isIso,
    ``HigherToposTheory.NToposGeometricMorphisms.isToposObject,
    ``HigherToposTheory.NToposGeometricMorphisms.isClosedUnderIsomorphisms_isToposObject,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricHom,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricHom_homMk_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.isMultiplicative_isGeometricHom,
    ``HigherToposTheory.NToposGeometricMorphisms.isGeometricHom_of_isIso,
    ``HigherToposTheory.NToposGeometricMorphisms.topRMorphismProperty,
    ``HigherToposTheory.NToposGeometricMorphisms.topRMorphismProperty_isMultiplicative,
    ``HigherToposTheory.NToposGeometricMorphisms.topRHomotopyInclusion,
    ``HigherToposTheory.NToposGeometricMorphisms.topRHomotopyInclusion_faithful,
    ``HigherToposTheory.NToposGeometricMorphisms.topRHomotopyInclusion_obj_injective,
    ``HigherToposTheory.NToposGeometricMorphisms.topR,
    ``HigherToposTheory.NToposGeometricMorphisms.topR_quasicategory,
    ``HigherToposTheory.NToposGeometricMorphisms.topR_innerFibration_ι,
    ``HigherToposTheory.NToposGeometricMorphisms.topR_isoPullback,
    ``HigherToposTheory.NToposGeometricMorphisms.topR_eq_inf,
    ``HigherToposTheory.NToposGeometricMorphisms.mem_topR_obj_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.mem_topR_obj_zero_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.edge_mem_topR_iff,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeOfFunctor,
    ``HigherToposTheory.NToposGeometricMorphisms.edgeOfFunctor_mem_topR_iff ]

-- CWComplexHomotopyCategory (HTT Example 1.1.3.3)
example : List Lean.Name :=
  [``HigherToposTheory.CWComplexHomotopyCategory.CWTopCat,
    ``HigherToposTheory.CWComplexHomotopyCategory.HomotopyCategoryOfSpaces,
    ``HigherToposTheory.CWComplexHomotopyCategory.homotopicSetoid,
    ``HigherToposTheory.CWComplexHomotopyCategory.ofCW,
    ``HigherToposTheory.CWComplexHomotopyCategory.homClass,
    ``HigherToposTheory.CWComplexHomotopyCategory.homClass_eq_iff,
    ``HigherToposTheory.CWComplexHomotopyCategory.homClass_id,
    ``HigherToposTheory.CWComplexHomotopyCategory.homClass_comp,
    ``HigherToposTheory.CWComplexHomotopyCategory.homEquivHomotopyClasses,
    ``HigherToposTheory.CWComplexHomotopyCategory.homEquivHomotopyClasses_homClass,
    ``HigherToposTheory.CWComplexHomotopyCategory.homEquivHomotopyClasses_symm_mk,
    ``HigherToposTheory.CWComplexHomotopyCategory.homEquivHomotopyClasses_id,
    ``HigherToposTheory.CWComplexHomotopyCategory.homEquivHomotopyClasses_comp,
    ``HigherToposTheory.CWComplexHomotopyCategory.isIso_homClass_iff_homotopyEquiv,
    ``HigherToposTheory.CWComplexHomotopyCategory.classicalCWToAbstract,
    ``HigherToposTheory.CWComplexHomotopyCategory.cw_postcomp_homotopic_surjective,
    ``HigherToposTheory.CWComplexHomotopyCategory.cw_postcomp_homotopic_injective,
    ``HigherToposTheory.CWComplexHomotopyCategory.cw_postcomp_homotopyClasses_bijective,
    ``HigherToposTheory.CWComplexHomotopyCategory.cwWhitehead,
    ``HigherToposTheory.CWComplexHomotopyCategory.cwWhitehead_toFun,
    ``HigherToposTheory.CWComplexHomotopyCategory.isIso_homClass_iff_weakHomotopyEquivalence,
    ``HigherToposTheory.CWComplexHomotopyCategory.realizationClassicalCW,
    ``HigherToposTheory.CWComplexHomotopyCategory.ofRealization,
    ``HigherToposTheory.CWComplexHomotopyCategory.ofRealization_obj,
    ``HigherToposTheory.CWComplexHomotopyCategory.toGeometricHomotopyCategory_map_eq_of_homotopic,
    ``HigherToposTheory.CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor,
    ``HigherToposTheory.CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor_obj,
    ``HigherToposTheory.CWComplexHomotopyCategory.toGeometricHomotopyCategoryFunctor_map,
    ``HigherToposTheory.CWComplexHomotopyCategory.cwApproximationFunctor,
    ``HigherToposTheory.CWComplexHomotopyCategory.cgWeakEquivalences_isInvertedBy_cwApproximationFunctor,
    ``HigherToposTheory.CWComplexHomotopyCategory.fromGeometricHomotopyCategoryFunctor,
    ``HigherToposTheory.CWComplexHomotopyCategory.fromGeometricHomotopyCategoryFunctorIso,
    ``HigherToposTheory.CWComplexHomotopyCategory.cwCounitNatIso,
    ``HigherToposTheory.CWComplexHomotopyCategory.geometricCounitNatIso,
    ``HigherToposTheory.CWComplexHomotopyCategory.homotopyCategoryOfSpacesEquivGeometric,
    ``HigherToposTheory.CWComplexHomotopyCategory.homotopyCategoryOfSpacesEquivSimplicial,
    ``HigherToposTheory.CWComplexHomotopyCategory.cwApproximationFunctor_isLocalization]

-- CoherentSimplexHomSpaces (HTT Remark 1.1.5.2)
example : List Lean.Name :=
  [``HigherToposTheory.CoherentSimplexHomSpaces.objEquiv,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedObjEquiv,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedVertex_label,
    ``HigherToposTheory.CoherentSimplexHomSpaces.SubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.minSubset_isBot,
    ``HigherToposTheory.CoherentSimplexHomSpaces.maxSubset_isTop,
    ``HigherToposTheory.CoherentSimplexHomSpaces.homIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedHomIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.isEmpty_subsetPoset_of_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.hom_isInitial_of_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.isEmpty_hom_of_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedHom_isInitial_of_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.hom_isTerminal_self,
    ``HigherToposTheory.CoherentSimplexHomSpaces.homIsoPoint_self,
    ``HigherToposTheory.CoherentSimplexHomSpaces.subsetPosetOrderIsoCube,
    ``HigherToposTheory.CoherentSimplexHomSpaces.card_subsetPoset_of_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.nerveCubeIso,
    ``HigherToposTheory.CoherentSimplexHomSpaces.homIsoCube,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedHomIsoCube,
    ``HigherToposTheory.CoherentSimplexHomSpaces.unionOrderHom,
    ``HigherToposTheory.CoherentSimplexHomSpaces.nerveUnion,
    ``HigherToposTheory.CoherentSimplexHomSpaces.eComp_comp_homIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedComp_comp_homIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.eId_comp_homIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.endpointVertex_comp_homIsoNerveSubsetPoset,
    ``HigherToposTheory.CoherentSimplexHomSpaces.endpointVertex_comp_eq_iff,
    ``HigherToposTheory.CoherentSimplexHomSpaces.homVertex_eq_iteratedEndpointComposite_existsUnique,
    ``HigherToposTheory.CoherentSimplexHomSpaces.nonDegenerateEdge_of_lt_lt,
    ``HigherToposTheory.CoherentSimplexHomSpaces.comparisonFunctor_unique,
    ``HigherToposTheory.CoherentSimplexHomSpaces.nerveSubsetPoset_isWeaklyContractible_of_le,
    ``HigherToposTheory.CoherentSimplexHomSpaces.nerveSubsetPoset_isWeaklyContractible_of_top,
    ``HigherToposTheory.CoherentSimplexHomSpaces.hom_isWeaklyContractible_of_le,
    ``HigherToposTheory.CoherentSimplexHomSpaces.comparisonFunctor_map_weakEquivalence,
    ``HigherToposTheory.CoherentSimplexHomSpaces.comparisonFunctor_isGeometricEquivalence,
    ``HigherToposTheory.CoherentSimplexHomSpaces.comparisonFunctor_bergnerWeakEquivalence,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedComparisonFunctor_map_weakEquivalence,
    ``HigherToposTheory.CoherentSimplexHomSpaces.realizedComparisonFunctor_isGeometricEquivalence,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialOrdinal,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialAugmentation,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialAugmentation_unique,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialThickening_latchingMapIso,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialThickening_relativeLatching_cofibration,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialThickening_obj_cofibrant,
    ``HigherToposTheory.CoherentSimplexHomSpaces.exists_cosimplicialModelCategory_cofibrantReplacement,
    ``HigherToposTheory.CoherentSimplexHomSpaces.cosimplicialThickening_reedyCofibrantReplacement]

-- AccessibleFunctorsDefinition (HTT Definition 5.4.2.5 and Remark 5.4.2.6)
example : List Lean.Name :=
  [``HigherToposTheory.AccessibleFunctorsDefinition.IsKappaAccessible,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessible,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsKappaAccessible.indObjects,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessible.indObjects,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsKappaAccessible.of_categoricalEquivalences,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessible.of_categoricalEquivalences,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsKappaAccessible.hasSmallKappaFilteredColimits,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessible.exists_hasSmallKappaFilteredColimits,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isKappaAccessible_lift_iff,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_of_le,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_iff_forall_le,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_id,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_comp,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_comp_max,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_iff_of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_iff_of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_of_categoricalEquivalences,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_const,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isSmallKappaContinuous_lift_iff,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isEventuallySmallKappaContinuous_iff_exists_regular,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isEventuallySmallKappaContinuous_iff_eventually_forall,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.id,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.comp,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isEventuallySmallKappaContinuous_iff_of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isEventuallySmallKappaContinuous_iff_of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.of_categoricalEquivalences,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsEventuallySmallKappaContinuous.const,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isAccessibleFunctor_iff_exists_regular,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isAccessibleFunctor_iff_eventually_forall,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.forall_of_le,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.of_preserves_colimits,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.id,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.comp_eventuallyContinuous,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.comp,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.of_areHomotopic,
    ``HigherToposTheory.AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.of_isEquivalenceCylinder,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.const,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.indObjects_inclusion,
    ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.indObjects_evaluation,
    ``HigherToposTheory.AccessibleFunctorsDefinition.SmallSubsets,
    ``HigherToposTheory.AccessibleFunctorsDefinition.NoColimitPoset,
    ``HigherToposTheory.AccessibleFunctorsDefinition.NoColimitLE,
    ``HigherToposTheory.AccessibleFunctorsDefinition.not_hasSmallKappaFilteredColimits_nerve_noColimitPoset,
    ``HigherToposTheory.AccessibleFunctorsDefinition.not_isAccessible_nerve_noColimitPoset,
    ``HigherToposTheory.AccessibleFunctorsDefinition.exists_accessibleFunctor_to_nonAccessible]

-- CoherentDiagramComparison
example : List Lean.Name :=
  [``HigherToposTheory.CoherentDiagramComparison.underlyingToSingular,
    ``HigherToposTheory.CoherentDiagramComparison.forgetEnrichmentFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.underlyingToSingular_map_apply,
    ``HigherToposTheory.CoherentDiagramComparison.underlyingToSingular_map_injective,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.smallFunctorOrdinaryNerve,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfSmallFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfSmallFunctor_vertex,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfSmallFunctor_homotopy_const,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_app,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_eq_coherentDiagramOfStrict,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_vertex,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_app_obj,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_edge,
    ``HigherToposTheory.CoherentDiagramComparison.simplicialNerveEdgeHom_coherentDiagramOfFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_map_eq_const,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_homotopy_const,
    ``HigherToposTheory.CoherentDiagramComparison.nerveMap_comp_coherentDiagramOfFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_comp_topologicalNerve,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramOfFunctor_injective,
    ``HigherToposTheory.CoherentDiagramComparison.coherentDiagramPostcomposition_isCategoricalEquivalence_mixed,
    ``HigherToposTheory.CoherentDiagramComparison.exists_coherentDiagramLift_mixed,
    ``HigherToposTheory.CoherentDiagramComparison.exists_coherentDiagramLift_of_strict_mixed,
    ``HigherToposTheory.CoherentDiagramComparison.nonStrictTriangle,
    ``HigherToposTheory.CoherentDiagramComparison.nonStrictTriangle_homotopy_nonconst,
    ``HigherToposTheory.CoherentDiagramComparison.nonStrictTriangle_ne_coherentDiagramOfFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.exists_nonStrict_coherentDiagram,
    ``HigherToposTheory.CoherentDiagramComparison.RayMonoid,
    ``HigherToposTheory.CoherentDiagramComparison.WalkingIdem,
    ``HigherToposTheory.CoherentDiagramComparison.walkingIdemTarget,
    ``HigherToposTheory.CoherentDiagramComparison.rayCategory,
    ``HigherToposTheory.CoherentDiagramComparison.collapseRay,
    ``HigherToposTheory.CoherentDiagramComparison.collapseRay_isGeometricEquivalence,
    ``HigherToposTheory.CoherentDiagramComparison.walkingIdemIdFunctor,
    ``HigherToposTheory.CoherentDiagramComparison.rayHomVal,
    ``HigherToposTheory.CoherentDiagramComparison.strictFunctor_ray_trivial,
    ``HigherToposTheory.CoherentDiagramComparison.strictFunctor_collapseRay_not_homotopic_id,
    ``HigherToposTheory.CoherentDiagramComparison.exists_equivalence_strictDiagram_no_strictLift,
    ``HigherToposTheory.CoherentDiagramComparison.exists_coherentDiagram_not_equivalent_to_strict]

-- BasisSheafRestrictionFailure (HTT Warning 7.1.1.4)
example : List Lean.Name :=
  [``HigherToposTheory.BasisSheafRestrictionFailure.IsBasisCoveringSieve,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisCoveringSieve_maximal,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisCoveringSieve_pullback,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisCoveringSieve_trans,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisSheaf_iff_forall_isBasisCoveringSieve,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisSheafObjects,
    ``HigherToposTheory.BasisSheafRestrictionFailure.sheavesOfBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.instQuasicategorySheavesOfBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.mem_sheavesOfBasis_vertex,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisSheafDiagram,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisSheafEvaluation,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisSheafValue,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisRestriction_ι,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisRestriction_eval,
    ``HigherToposTheory.BasisSheafRestrictionFailure.basisSheafDiagram_basisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisSheaf_comp_basisInclusion_of_inter_closed,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisSheaf_of_forall_mem_coveringSieve,
    ``HigherToposTheory.BasisSheafRestrictionFailure.sheavesOfBasis_eq_top_of_forall_mem_coveringSieve,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isIso_basisRestriction_univ,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isCategoricalEquivalence_basisRestriction_univ,
    ``HigherToposTheory.BasisSheafRestrictionFailure.trivialKanFibrations_basisRestriction_of_inter_closed,
    ``HigherToposTheory.BasisSheafRestrictionFailure.categoricalEquivalences_basisRestriction_of_inter_closed,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isCategoricalEquivalence_basisRestriction_of_inter_closed,
    ``HigherToposTheory.BasisSheafRestrictionFailure.trivialKanFibrations_basisRestriction_spaces,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isCategoricalEquivalence_basisRestriction_spaces,
    ``HigherToposTheory.BasisSheafRestrictionFailure.PseudoSphereSpace,
    ``HigherToposTheory.BasisSheafRestrictionFailure.pseudoSphereSmallestOpen,
    ``HigherToposTheory.BasisSheafRestrictionFailure.mem_pseudoSphereSmallestOpen_iff,
    ``HigherToposTheory.BasisSheafRestrictionFailure.pseudoSphereSmallestOpen_le_of_mem,
    ``HigherToposTheory.BasisSheafRestrictionFailure.pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasis_pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isTopologicalBasis_pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.not_inter_closed_pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.mem_of_isBasisCoveringSieve_pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasisSheaf_pseudoSphereSmallestOpenBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.pseudoSphereBasisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.exists_nonIso_sheaves_with_iso_basisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.not_isEquivalence_mapHomotopyCategory_pseudoSphereBasisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.not_isCategoricalEquivalence_pseudoSphereBasisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.not_categoricalEquivalences_pseudoSphereBasisRestriction,
    ``HigherToposTheory.BasisSheafRestrictionFailure.warning_7_1_1_4,
    ``HigherToposTheory.BasisSheafRestrictionFailure.pseudoSphereExtendedBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.isBasis_pseudoSphereExtendedBasis,
    ``HigherToposTheory.BasisSheafRestrictionFailure.exists_sheaf_not_isBasisSheaf_extendedBasis]

-- PointedGroupEMDefinition (HTT Definition 7.2.2.1)
example : List Lean.Name :=
  [ ``HigherToposTheory.PointedGroupEMDefinition.IsPointedObject,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedObject_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedObject_arrowVertexOfEdge_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjectProperty,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjects_eq_fullSubcategory_isPointedObject,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_pointedObjects_obj_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_pointedObjects_obj_zero_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_pointedObjects_arrowVertexOfEdge_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjects_source_isFinal,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjectsTarget_app_zero,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedObject_iff_of_iso,
    ``HigherToposTheory.PointedGroupEMDefinition.finalUndercategoryToPointed_vertex_isPointedObject,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjectsFullSubcategoryPullbackIso,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedObjectsFullSubcategoryPullbackIso_hom_fst,
    ``HigherToposTheory.PointedGroupEMDefinition.isGroupObject_iff_groupoid_and_final_degree_zero,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjects_eq_fullSubcategory_groupObjectProperty,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_groupObjects_obj_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_groupObjects_obj_zero_iff_groupoid_and_final,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_groupObjects_symm_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjects_le_groupoidObjects,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsToGroupoidObjects,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsToGroupoidObjects_ι,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectInGroupoidProperty,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsInGroupoidObjects,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_groupObjectsInGroupoidObjects_obj_zero_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsIsoInGroupoidObjects,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsIsoInGroupoidObjects_hom_ι,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsIsoInGroupoidObjects_inv_toGroupoidObjects,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsFullSubcategoryPullbackIso,
    ``HigherToposTheory.PointedGroupEMDefinition.groupObjectsFullSubcategoryPullbackIso_hom_fst,
    ``HigherToposTheory.PointedGroupEMDefinition.isGroupObject_const_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.isEilenbergMacLaneObject_iff_isPointedObject,
    ``HigherToposTheory.PointedGroupEMDefinition.IsPointedEilenbergMacLaneObject,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_iff_val,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectProperty,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjects_eq_fullSubcategory,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_eilenbergMacLaneObjects_obj_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.pointedEilenbergMacLaneProperty,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsInPointed,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_eilenbergMacLaneObjectsInPointed_obj_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.mem_eilenbergMacLaneObjectsInPointed_obj_zero_iff,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed_ι,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsIsoInPointed,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsIsoInPointed_hom_ι,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsIsoInPointed_inv_toPointed,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsIsoInPointed_hom_ι_comp,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsInPointedPullbackIso,
    ``HigherToposTheory.PointedGroupEMDefinition.eilenbergMacLaneObjectsInPointedPullbackIso_hom_fst,
    ``HigherToposTheory.PointedGroupEMDefinition.isNConnectiveObject_iff_of_iso,
    ``HigherToposTheory.PointedGroupEMDefinition.isEilenbergMacLaneObject_iff_of_iso,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_iff_of_iso,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_pointedZeroVertex,
    ``HigherToposTheory.PointedGroupEMDefinition.isEilenbergMacLaneObject_pointedZeroVertex,
    ``HigherToposTheory.PointedGroupEMDefinition.isEilenbergMacLaneObject_iff_of_isLocalizationMorphism,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_iff_of_isLocalizationMorphism,
    ``HigherToposTheory.PointedGroupEMDefinition.isPointedEilenbergMacLaneObject_iff_exists_truncation_isFinal ]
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
-- Accessibility is not preserved by raising the cardinal
example : List Lean.Name :=
  [``HasSmallKappaFilteredColimits.exists_isLUB_range,
    ``IsKappaAccessibleQuasicategory.exists_diagram_isLUB,
    ``IsKappaCompactObject.exists_le_of_isLUB,
    ``KappaIdeal.exists_upperBound,
    ``KappaIdeal.mem_iff_of_isLUB,
    ``exists_categoricalEquivalences_indObjects_nerve_kappaIdeal]
-- CellLikeANRMaps
example : List Lean.Name :=
  [``HigherToposTheory.IsAbsoluteNeighborhoodRetract,
    ``HigherToposTheory.isAbsoluteNeighborhoodRetract_of_tietzeExtension,
    ``HigherToposTheory.IsSectionsEquivalence,
    ``HigherToposTheory.isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence,
    ``HigherToposTheory.hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract,
    ``HigherToposTheory.RestrictsToHomotopyEquivalences,
    ``HigherToposTheory.cellLike_tfae]
-- EssentiallySmallRealizationFibers
example : List Lean.Name :=
  [``isRegular_univ,
    ``hasCardinalLT_univ_iff_small,
    ``isKappaSmall_univ_iff,
    ``isEssentiallyCardinalSmallSpace_univ_iff,
    ``hasEssentiallyCardinalSmallComponents_univ_iff,
    ``hasEssentiallyCardinalSmallFibers_univ_iff,
    ``hasEssentiallySmallFibers_geometricRealization]
-- PostnikovTowers (HTT Definition 5.5.6.23)
example : List Lean.Name :=
  [``HigherToposTheory.PostnikovTowers.towerPoset,
   ``HigherToposTheory.PostnikovTowers.towerNerve,
   ``HigherToposTheory.PostnikovTowers.towerIndex,
   ``HigherToposTheory.PostnikovTowers.pretowerPoset,
   ``HigherToposTheory.PostnikovTowers.pretowerNerve,
   ``HigherToposTheory.PostnikovTowers.pretowerIndex,
   ``HigherToposTheory.PostnikovTowers.pretowerPosetIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexIncl,
   ``HigherToposTheory.PostnikovTowers.mono_pretowerNerveIncl,
   ``HigherToposTheory.PostnikovTowers.mono_pretowerIndexIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal_of,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal_eq_iff,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexIncl_app_vertex,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerSuccEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_comp_incl,
   ``HigherToposTheory.PostnikovTowers.pretowerSuccEdge_comp_incl,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_app_zero,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_zero,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_one,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_refl,
   ``HigherToposTheory.PostnikovTowers.eq_pretowerIndexEdge,
   ``HigherToposTheory.PostnikovTowers.Tower,
   ``HigherToposTheory.PostnikovTowers.Pretower,
   ``HigherToposTheory.PostnikovTowers.towerCategory,
   ``HigherToposTheory.PostnikovTowers.pretowerCategory,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram,
   ``HigherToposTheory.PostnikovTowers.pretowerDiagramVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerDiagramVertex_pretowerVertexDiagram,
   ``HigherToposTheory.PostnikovTowers.towerRestriction,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram_towerRestriction,
   ``HigherToposTheory.PostnikovTowers.towerRestriction_naturality,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovTower,
   ``HigherToposTheory.PostnikovTowers.postnikovTowers,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower.isTruncatedObject,
   ``HigherToposTheory.PostnikovTowers.isLocalizationMorphism_const_iff,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower.isLocalizationMorphism_le,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_iff_forall_le,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowerProperty,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowers,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget_ι,
   ``HigherToposTheory.PostnikovTowers.HasConvergentPostnikovTowers,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_const_iff,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_const_iff,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_iff_of_iso,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_iff_of_iso,
   ``HigherToposTheory.PostnikovTowers.isClosedUnderIsomorphisms_postnikovTowerProperty,
   ``HigherToposTheory.PostnikovTowers.isClosedUnderIsomorphisms_postnikovPretowerProperty,
   ``HigherToposTheory.PostnikovTowers.isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.postnikovTowersMap,
   ``HigherToposTheory.PostnikovTowers.postnikovTowersMap_ι,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowersMap,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowersMap_ι,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget_naturality_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.categoricalEquivalences_postnikovTowersMap,
   ``HigherToposTheory.PostnikovTowers.categoricalEquivalences_postnikovPretowersMap,
   ``HigherToposTheory.PostnikovTowers.hasConvergentPostnikovTowers_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.hasConvergentPostnikovTowers_point]

-- TruncationTowerFibration (HTT Remark 5.5.6.24)
example : List Lean.Name :=
  [ ``HigherToposTheory.TruncationTowerFibration.ExtendedNat
  , ``HigherToposTheory.TruncationTowerFibration.Index
  , ``HigherToposTheory.TruncationTowerFibration.totalSubcomplex
  , ``HigherToposTheory.TruncationTowerFibration.total
  , ``HigherToposTheory.TruncationTowerFibration.proj
  , ``HigherToposTheory.TruncationTowerFibration.PretowerNerve
  , ``HigherToposTheory.TruncationTowerFibration.PretowerIndex
  , ``HigherToposTheory.TruncationTowerFibration.pretowerNerveInclusion
  , ``HigherToposTheory.TruncationTowerFibration.pretowerInclusion
  , ``HigherToposTheory.TruncationTowerFibration.pretowerNerveVertex
  , ``HigherToposTheory.TruncationTowerFibration.pretowerVertex
  , ``HigherToposTheory.TruncationTowerFibration.pretowerIndexNat
  , ``HigherToposTheory.TruncationTowerFibration.pretowerEdge
  , ``HigherToposTheory.TruncationTowerFibration.pretowerTotal
  , ``HigherToposTheory.TruncationTowerFibration.pretowerProj
  , ``HigherToposTheory.TruncationTowerFibration.innerFibration_proj
  , ``HigherToposTheory.TruncationTowerFibration.isCartesianFibration_proj
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianEdge_of_nat_target_iff
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianEdge_of_top_target_iff
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_proj
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_proj_of_isInfinityTopos
  , ``HigherToposTheory.TruncationTowerFibration.isCartesianFibration_pretowerProj
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_pretowerProj
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_pretowerProj_of_isInfinityTopos
  , ``HigherToposTheory.TruncationTowerFibration.topFiberInclusion
  , ``HigherToposTheory.TruncationTowerFibration.topFiberIso
  , ``HigherToposTheory.TruncationTowerFibration.natFiberInclusion
  , ``HigherToposTheory.TruncationTowerFibration.natFiberIso
  , ``HigherToposTheory.TruncationTowerFibration.truncatedInclusion
  , ``HigherToposTheory.TruncationTowerFibration.topToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isCartesianFibration_topToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isAssociatedRight_topToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isAssociatedLeft_topToNatCorrespondence_iff
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_topToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.natToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isCartesianFibration_natToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isAssociatedRight_natToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isAssociatedLeft_natToNatCorrespondence_iff
  , ``HigherToposTheory.TruncationTowerFibration.isAssociatedLeft_natToNatCorrespondence_of_truncation
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianFibration_natToNatCorrespondence
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianSection_proj_iff_isPostnikovTower
  , ``HigherToposTheory.TruncationTowerFibration.postnikovTowersIsoCocartesianSections
  , ``HigherToposTheory.TruncationTowerFibration.postnikovEvalTop_comm_cocartesianSections
  , ``HigherToposTheory.TruncationTowerFibration.isCategoricalEquivalence_cocartesianSectionsEvaluation_top
  , ``HigherToposTheory.TruncationTowerFibration.pretowerCategory
  , ``HigherToposTheory.TruncationTowerFibration.pretowerVertexDiagram
  , ``HigherToposTheory.TruncationTowerFibration.IsPostnikovPretower
  , ``HigherToposTheory.TruncationTowerFibration.postnikovPretowerProperty
  , ``HigherToposTheory.TruncationTowerFibration.postnikovPretowers
  , ``HigherToposTheory.TruncationTowerFibration.IsPostnikovPretower.isTruncatedObject
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianEdge_pretowerProj_iff
  , ``HigherToposTheory.TruncationTowerFibration.IsPostnikovPretower.isLocalizationMorphism_natToNat
  , ``HigherToposTheory.TruncationTowerFibration.isCocartesianSection_pretowerProj_iff_isPostnikovPretower
  , ``HigherToposTheory.TruncationTowerFibration.postnikovPretowersIsoCocartesianSections
  , ``HigherToposTheory.TruncationTowerFibration.postnikovTowerToPretower
  , ``HigherToposTheory.TruncationTowerFibration.cocartesianSectionsToPretower
  , ``HigherToposTheory.TruncationTowerFibration.postnikovTowerForget_comm_cocartesianSections
  , ``HigherToposTheory.TruncationTowerFibration.postnikovTowerToPretower_comm_cocartesianSections
  , ``HigherToposTheory.TruncationTowerFibration.postnikovTowerForget_eq_iso_comp_cocartesianSectionsToPretower
  , ``HigherToposTheory.TruncationTowerFibration.hasConvergentPostnikovTowers_iff_categoricalEquivalences_cocartesianSectionsToPretower
  ]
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
-- SpacesVsSetSheaves
example : List Lean.Name :=
  [ ``HigherToposTheory.SpacesVsSetSheaves.SetSheaves,
    ``HigherToposTheory.SpacesVsSetSheaves.isDiscreteObject_nerve,
    ``HigherToposTheory.SpacesVsSetSheaves.discretePresheavesFunctor,
    ``HigherToposTheory.SpacesVsSetSheaves.discretePresheavesFunctor_vertex,
    ``HigherToposTheory.SpacesVsSetSheaves.discretePresheavesFunctor_edge_evalAtVertex,
    ``HigherToposTheory.SpacesVsSetSheaves.isSheaf_discreteSpacesDiagram_iff,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesInclusion,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesInclusion_ι,
    ``HigherToposTheory.SpacesVsSetSheaves.sheafDiagram_setSheavesInclusion_vertex,
    ``HigherToposTheory.SpacesVsSetSheaves.isDiscreteObject_setSheavesInclusion_vertex,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesToTruncated,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesToTruncated_comp_ι,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesToDiscreteObjects,
    ``HigherToposTheory.SpacesVsSetSheaves.isEquivalence_setSheavesToDiscreteObjects,
    ``HigherToposTheory.SpacesVsSetSheaves.setSheavesEquivalenceDiscreteObjects,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_setSheavesToTruncated,
    ``HigherToposTheory.SpacesVsSetSheaves.isFullyFaithful_setSheavesInclusion,
    ``HigherToposTheory.SpacesVsSetSheaves.mem_essImage_setSheavesInclusion_iff,
    ``HigherToposTheory.SpacesVsSetSheaves.kanComplex_nerve_singleObj,
    ``HigherToposTheory.SpacesVsSetSheaves.classifyingSpace,
    ``HigherToposTheory.SpacesVsSetSheaves.not_isHomotopyTruncated_zero_classifyingSpace,
    ``HigherToposTheory.SpacesVsSetSheaves.ZMod2Group,
    ``HigherToposTheory.SpacesVsSetSheaves.classifyingSpaceZMod2,
    ``HigherToposTheory.SpacesVsSetSheaves.not_isHomotopyTruncated_zero_classifyingSpaceZMod2,
    ``HigherToposTheory.SpacesVsSetSheaves.skyscraperSpaceDiagram,
    ``HigherToposTheory.SpacesVsSetSheaves.skyscraperSpaceDiagram_vertex_of_mem,
    ``HigherToposTheory.SpacesVsSetSheaves.skyscraperSpaceDiagram_vertex_of_notMem,
    ``HigherToposTheory.SpacesVsSetSheaves.isSheaf_skyscraperSpaceDiagram,
    ``HigherToposTheory.SpacesVsSetSheaves.skyscraperSpaceSheaf,
    ``HigherToposTheory.SpacesVsSetSheaves.sheafValue_skyscraperSpaceSheaf_of_mem,
    ``HigherToposTheory.SpacesVsSetSheaves.sheafValue_skyscraperSpaceSheaf_top,
    ``HigherToposTheory.SpacesVsSetSheaves.not_isTruncatedObject_zero_skyscraperSpaceSheaf,
    ``HigherToposTheory.SpacesVsSetSheaves.exists_not_isDiscreteObject_sheavesOfSpace,
    ``HigherToposTheory.SpacesVsSetSheaves.not_essSurj_truncatedObjects_zero_ι,
    ``HigherToposTheory.SpacesVsSetSheaves.not_isCategoricalEquivalence_truncatedObjects_zero_ι,
    ``HigherToposTheory.SpacesVsSetSheaves.not_isCategoricalEquivalence_setSheavesInclusion,
    ``HigherToposTheory.SpacesVsSetSheaves.not_exists_categoricalEquivalence_to_nerve,
    ``HigherToposTheory.SpacesVsSetSheaves.not_exists_categoricalEquivalence_from_nerve,
    ``HigherToposTheory.SpacesVsSetSheaves.not_exists_categoricalEquivalence_setSheaves,
    ``HigherToposTheory.SpacesVsSetSheaves.isFinal_sheavesOfSpace_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isDiscreteObject_sheavesOfSpace_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.truncatedObjects_zero_sheavesOfSpace_eq_top_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_truncatedObjects_zero_ι_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_setSheavesInclusion_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_toTerminal_of_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_truncatedObjects_zero_ι_iff_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.isCategoricalEquivalence_setSheavesInclusion_iff_isEmpty,
    ``HigherToposTheory.SpacesVsSetSheaves.exists_categoricalEquivalence_nerve_iff_isEmpty ]
-- WielandProfiniteSite
example : List Lean.Name :=
  [``HigherToposTheory.WielandProfiniteSite.WielandObj,
    ``HigherToposTheory.WielandProfiniteSite.WielandHom,
    ``HigherToposTheory.WielandProfiniteSite.le_of_hom,
    ``HigherToposTheory.WielandProfiniteSite.hom_apply_eq_castHom_add_zero,
    ``HigherToposTheory.WielandProfiniteSite.hom_ext_zero,
    ``HigherToposTheory.WielandProfiniteSite.homOf,
    ``HigherToposTheory.WielandProfiniteSite.proj,
    ``HigherToposTheory.WielandProfiniteSite.translate,
    ``HigherToposTheory.WielandProfiniteSite.translateIso,
    ``HigherToposTheory.WielandProfiniteSite.homEquiv,
    ``HigherToposTheory.WielandProfiniteSite.isEmpty_hom_of_lt,
    ``HigherToposTheory.WielandProfiniteSite.nonempty_hom_iff,
    ``HigherToposTheory.WielandProfiniteSite.card_hom,
    ``HigherToposTheory.WielandProfiniteSite.surjective_hom,
    ``HigherToposTheory.WielandProfiniteSite.wielandRightOre,
    ``HigherToposTheory.WielandProfiniteSite.wielandTopology,
    ``HigherToposTheory.WielandProfiniteSite.mem_wielandTopology_iff,
    ``HigherToposTheory.WielandProfiniteSite.bot_not_mem_wielandTopology,
    ``HigherToposTheory.WielandProfiniteSite.exists_proj_mem_of_mem_wielandTopology,
    ``HigherToposTheory.WielandProfiniteSite.wielandInfinityTopology,
    ``HigherToposTheory.WielandProfiniteSite.wielandInfinitySheaves,
    ``HigherToposTheory.WielandProfiniteSite.emptyCoverSieve_wielandInfinityTopology_eq_bot,
    ``HigherToposTheory.WielandProfiniteSite.isInitial_wielandInfinitySheaves_iff,
    ``HigherToposTheory.WielandProfiniteSite.isSheaf_wielandTopology_iff,
    ``HigherToposTheory.WielandProfiniteSite.wielandTopology_subcanonical,
    ``HigherToposTheory.WielandProfiniteSite.isOpen_stabilizer_iff_exists_level,
    ``HigherToposTheory.WielandProfiniteSite.isOpen_stabilizer_iff_continuous_vadd,
    ``HigherToposTheory.WielandProfiniteSite.ContinuousZpSet,
    ``HigherToposTheory.WielandProfiniteSite.ContinuousZpSet.Hom,
    ``HigherToposTheory.WielandProfiniteSite.ContinuousZpSet.isoOfBijective,
    ``HigherToposTheory.WielandProfiniteSite.ContinuousZpSet.exists_level_fixed,
    ``HigherToposTheory.WielandProfiniteSite.ContinuousZpSet.continuous_vadd,
    ``HigherToposTheory.WielandProfiniteSite.quotientContinuousZpSet,
    ``HigherToposTheory.WielandProfiniteSite.trivialContinuousZpSet,
    ``HigherToposTheory.WielandProfiniteSite.fixedPoints,
    ``HigherToposTheory.WielandProfiniteSite.continuousZpSetToSheaf,
    ``HigherToposTheory.WielandProfiniteSite.Stalk,
    ``HigherToposTheory.WielandProfiniteSite.stalkMk,
    ``HigherToposTheory.WielandProfiniteSite.sheafToContinuousZpSet,
    ``HigherToposTheory.WielandProfiniteSite.wielandSheafEquivContinuousZpSet,
    ``HigherToposTheory.WielandProfiniteSite.yonedaContinuousZpSetIso]
-- SimplicialReedyModelStructure & SimplicialHomotopyColimitRealization (HTT Corollary A.2.9.30)
example : List Lean.Name :=
  [``HigherToposTheory.SimplicialHomotopyColimitRealization.simplexOpReedy,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.matchingLimitMap,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.relativeMatchingMap,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.IsReedyCofibrant,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.reedyCofibrations,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.reedyTrivialCofibrations,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.reedyFibrations,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.reedyTrivialFibrations,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isReedyCofibrant_iff_reedyCofibrations,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isReedyCofibrant_of_isProjectivelyCofibrant,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isReedyCofibrant_const,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.simplicialReedyModelCategory,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.simplicialReedyModelCategory_classes,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isReedyCofibrant_iff_isCofibrant,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.weightedCoend,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.realization,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.realizationFunctor,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.realizationAdjunction,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.realizationToColimit,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.weakEquivalence_realizationToColimit,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isQuillenAdjunction_realizationAdjunction,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.weakEquivalence_realizationMap,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.gammaOfReplacement,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.gammaOfReplacement_fac,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isIso_gammaOfReplacement,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.projectiveReplacement,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.homotopyColimit,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.gamma,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.gamma_fac,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.exists_iso_gammaOfReplacement,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isIso_gamma,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.corollary_A_2_9_30,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.ssetTensorCotensor,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.ssetTensorCotensor_isModelCompatible,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_isReedyCofibrant,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_realizationIso,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_realizationIso_natural,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_realizationIso_realizationToColimit,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_exists_iso_weightedGamma,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.sset_isIso_gamma,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.ssetOpTensorCotensor,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.ssetOpTensorCotensor_isModelCompatible,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexampleCosimplicial,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexampleReplacement,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexample_weakEquivalence_alpha,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.isEmpty_realization_counterexample,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexample_not_weakEquivalence_beta,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexample_not_isIso_gamma,
    ``HigherToposTheory.SimplicialHomotopyColimitRealization.counterexample_not_isReedyCofibrant]
-- UniversalToposSheafMorphisms (HTT 6.3.5.19, 6.3.5.22, 6.3.5.23)
example : List Lean.Name :=
  [``HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isEquivalenceEdge_const,
    ``HigherToposTheory.UniversalToposSheafMorphisms.IsEquivalenceEdge.comp_functor,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_postcomp_of_isLeftExact,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_horizontal,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_cube_top_of_faces,
    ``HigherToposTheory.UniversalToposSheafMorphisms.PreservesSmallLimits,
    ``HigherToposTheory.UniversalToposSheafMorphisms.limitPreservingFunctors,
    ``HigherToposTheory.UniversalToposSheafMorphisms.restrictToTopos,
    ``HigherToposTheory.UniversalToposSheafMorphisms.IsToposPresheafSheaf,
    ``HigherToposTheory.UniversalToposSheafMorphisms.sheavesOnLTop,
    ``HigherToposTheory.UniversalToposSheafMorphisms.sheafRestriction,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isLeftExact_sheafRestriction,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_limitPreservingFunctors_iff,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackSquare_sheavesOnLTop_iff,
    ``HigherToposTheory.UniversalToposSheafMorphisms.UniversalMorphismSystem,
    ``HigherToposTheory.UniversalToposSheafMorphisms.UniversalMorphismSystem.ofSheavesOnLTop,
    ``HigherToposTheory.UniversalToposSheafMorphisms.UniversalMorphismSystem.ofInfinityTopoi,
    ``HigherToposTheory.UniversalToposSheafMorphisms.UniversalMorphismSystem.inducedSquare,
    ``HigherToposTheory.UniversalToposSheafMorphisms.IsUniversalMorphism,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_of_isEquivalence,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_const,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_left_iff_outer_of_right,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_comp,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_of_comp_right,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_of_pullback,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isUniversalMorphism_of_pullback_vertical,
    ``HigherToposTheory.UniversalToposSheafMorphisms.isPullbackStableArrowClass_universalMorphisms]
-- SimplicialProductPreservingModel (HTT Remark 5.5.9.10)
example : List Lean.Name :=
  [``HigherToposTheory.SimplicialProductPreservingModel.strictPredicate,
    ``HigherToposTheory.SimplicialProductPreservingModel.StrictDiagram,
    ``HigherToposTheory.SimplicialProductPreservingModel.inclusion,
    ``HigherToposTheory.SimplicialProductPreservingModel.strictEvalAt,
    ``HigherToposTheory.SimplicialProductPreservingModel.FiniteProducts,
    ``HigherToposTheory.SimplicialProductPreservingModel.FiniteProducts.toOppositeProducts,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflectionObj,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflectionUnit,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflection,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflectionAdjunction,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflection_obj,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflectionAdjunction_unit_app,
    ``HigherToposTheory.SimplicialProductPreservingModel.isLocallyPresentable,
    ``HigherToposTheory.SimplicialProductPreservingModel.cotensor,
    ``HigherToposTheory.SimplicialProductPreservingModel.tensor,
    ``HigherToposTheory.SimplicialProductPreservingModel.weakEquivalenceClass,
    ``HigherToposTheory.SimplicialProductPreservingModel.fibrationClass,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflectedGenerators,
    ``HigherToposTheory.SimplicialProductPreservingModel.modelCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.weakEquivalences_eq,
    ``HigherToposTheory.SimplicialProductPreservingModel.fibrations_eq,
    ``HigherToposTheory.SimplicialProductPreservingModel.weakEquivalences_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.fibrations_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.isCombinatorialModelCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.isSimplicialModelCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.reflection_isQuillenAdjunction,
    ``HigherToposTheory.SimplicialProductPreservingModel.weaklyPreservesProducts_of_preserves,
    ``HigherToposTheory.SimplicialProductPreservingModel.weaklyPreservesProducts_iff_of_weakEquivalence,
    ``HigherToposTheory.SimplicialProductPreservingModel.unit_weakEquivalence,
    ``HigherToposTheory.SimplicialProductPreservingModel.HomotopyCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.toHomotopyCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.StrictHomotopyCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.toStrictHomotopyCategory,
    ``HigherToposTheory.SimplicialProductPreservingModel.derivedInclusion,
    ``HigherToposTheory.SimplicialProductPreservingModel.derivedInclusionComparison,
    ``HigherToposTheory.SimplicialProductPreservingModel.derivedInclusionComparison_isIso,
    ``HigherToposTheory.SimplicialProductPreservingModel.derivedInclusionFullyFaithful,
    ``HigherToposTheory.SimplicialProductPreservingModel.weaklyPreservesProducts_iff_of_iso,
    ``HigherToposTheory.SimplicialProductPreservingModel.essImage_derivedInclusion_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteProducts,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteDiagramEquiv,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteDiagramEquiv_weakEquivalences_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteDiagramEquiv_fibrations_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteDiagramEquiv_weaklyPreserves_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv_weakEquivalences_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv_fibrations_iff,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv_isQuillenAdjunction,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv_isQuillenEquivalence,
    ``HigherToposTheory.SimplicialProductPreservingModel.discreteStrictDiagramEquiv_inclusion]
-- InfinityToposIsSemitopos (HTT Remark 6.2.3.2)
example : List Lean.Name :=
  [``HigherToposTheory.InfinityToposIsSemitopos.IsSemitopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_iff,
    ``HigherToposTheory.InfinityToposIsSemitopos.IsSemitopos.admitsSmallColimits,
    ``HigherToposTheory.InfinityToposIsSemitopos.IsSemitopos.isCartesianFibration_arrowTarget,
    ``HigherToposTheory.InfinityToposIsSemitopos.IsSemitopos.isEffectiveGroupoid_of_isCechNerve,
    ``HigherToposTheory.InfinityToposIsSemitopos.isEffectiveGroupoid_of_isCechNerve,
    ``HigherToposTheory.InfinityToposIsSemitopos.effectiveCechNerves_of_smallUniversalColimits,
    ``HigherToposTheory.InfinityToposIsSemitopos.hasSmallUniversalColimits_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.isLocallySmallQuasicategory_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.isKappaAccessibleQuasicategory_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.isPresentableQuasicategory_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.effectiveCechNerves_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_of_isInfinityTopos,
    ``HigherToposTheory.InfinityToposIsSemitopos.hasSmallUniversalColimits_of_categoricalEquivalences,
    ``HigherToposTheory.InfinityToposIsSemitopos.IsSemitopos.of_categoricalEquivalences,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_iff_of_categoricalEquivalences,
    ``HigherToposTheory.InfinityToposIsSemitopos.isInfinityTopos_presheaves,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_spaces,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_presheaves,
    ``HigherToposTheory.InfinityToposIsSemitopos.isSemitopos_printedPresheaves]
-- HomotopyVsCohomologicalDim (HTT Corollary 7.2.2.30)
example : List Lean.Name :=
  [``HigherToposTheory.HomotopyVsCohomologicalDim.degreeOfWithBot,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.HasTruncatedConnectiveGlobalSections,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_mono,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasTruncatedConnectiveGlobalSections_mono,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_mono,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.rightMappingComponentsEquiv,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.nonempty_and_subsingleton_homotopyCategory_hom_of_hasTruncatedConnectiveGlobalSections,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.nonempty_and_subsingleton_homotopyCategory_hom_of_hasHomotopyDimensionLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.nonempty_and_subsingleton_pi0_of_hasHomotopyDimensionLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.isNConnective_one_pushforward_of_hasHomotopyDimensionLE,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.isNConnective_one_pushforward_eilenbergMacLane,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.isNConnectiveObject_truncation,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.nonempty_edge_of_kConnective_map_and_section,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections_of_bound,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_iff_hasTruncatedConnectiveGlobalSections_of_finite,
    ``HigherToposTheory.HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE]
-- FiniteFreeDiskReplacement
open HigherToposTheory.FreeDiskReplacement in
example : List Lean.Name :=
  [``nonempty_stab_of_isStablyFree, ``freeComplex, ``inclusion_projection, ``diskHomotopy,
    ``homotopyEquiv, ``exists_bounded_free_replacement]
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
