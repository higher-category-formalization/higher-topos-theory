module

import HigherToposTheory

/-!
# Public API tests for `HigherToposTheory.Chapter6.EtaleCompactGenerationObstruction`

Verifies that all public declarations of `HigherToposTheory.EtaleCompactGenerationObstruction`
resolve cleanly through `import HigherToposTheory` alone.
-/

namespace PublicAPI.Chapter6.EtaleCompactGenerationObstruction

open HigherToposTheory.EtaleCompactGenerationObstruction

-- Section 1: Abstract chart-and-detector compact-object obstruction
#check @infinityTopology
#check @siteSheaves
#check @isInfinityTopos_siteSheaves
#check @terminalPresheaf
#check @terminalSheaf
#check @isFinal_terminalSheaf
#check @emptyCoverSieve_eq_bot_of_bot_not_mem
#check @isInitial_siteSheaves_iff_of_bot_not_mem
#check @isCompactObject_of_isInitial_siteSheaves
#check @ChartDetectorObstruction
#check @isInitial_of_isCompactObject_of_chartObstruction
#check @isCompactObject_iff_isInitial_of_chartObstruction
#check @not_isCompactObject_of_isFinal_of_chartObstruction
#check @not_isCompactlyGeneratedQuasicategory_of_chartObstruction
#check @not_chartDetectorObstruction_punit

-- Section 2: Finite-field `Spec(𝔽_q)` / `G = ℤ̂` transitive cyclic orbit site
#check @Orbit
#check @Arrow
#check @residue
#check @zero
#check @translate
#check @act
#check @idArr
#check @compArr
#check @act_zero
#check @act_id
#check @act_comp
#check @same_shift
#check @ext_act
#check @IsEquivariant
#check @act_equivariant
#check @divisor_of_equivariant
#check @ofEquivariant
#check @ofEquivariant_act
#check @arrowEquiv
#check @act_eq_iff_mod
#check @deck_translation_in_fiber
#check @deck_free
#check @deck_torsor
#check @deckMap
#check @deckMap_act
#check @deckMap_over
#check @deck_comp_shift
#check @deck_torsor_arrows
#check @factorArr
#check @factorArr_comp
#check @Factors
#check @factors_iff
#check @lcmObj
#check @lcmProjection
#check @pullback_principal
#check @common_refinement
#check @any_nonempty_sieve_contains_refinement
#check @terminalOrbit
#check @isTerminal_terminalOrbit
#check @cyclicOrbitRightOre
#check @cyclicOrbitTopology
#check @mem_cyclicOrbitTopology_iff
#check @bot_not_mem_cyclicOrbitTopology
#check @cyclicOrbitTopology_subcanonical
#check @cyclicOrbitInfinityTopology
#check @cyclicOrbitSheaves
#check @isInfinityTopos_cyclicOrbitSheaves
#check @isInitial_cyclicOrbitSheaves_iff
#check @twoPowOrbit
#check @not_dvd_twoPow_succ
#check @cyclicTowerIndex
#check @cyclicFreeSpace
#check @cyclicRawStageObj
#check @cyclicTowerCocone
#check @cyclicStagePresheaf
#check @cyclicApexPresheaf
#check @isColimitDiagram_cyclicTowerCocone
#check @cyclicSheafification
#check @isQuasicategoryLeftAdjoint_cyclicSheafification
#check @isEmpty_kanValue_cyclicStagePresheaf
#check @isFinal_cyclicSheafification_apex
#check @CyclicOrbitMillerDescent
#check @chartDetectorObstruction_cyclicOrbit
#check @isInitial_of_isCompactObject_cyclicOrbitSheaves
#check @isCompactObject_iff_isInitial_cyclicOrbitSheaves
#check @not_isCompactObject_of_isFinal_cyclicOrbitSheaves
#check @not_isCompactlyGeneratedQuasicategory_cyclicOrbitSheaves

-- Section 3: Partial-labeling join poset and `𝔸¹_ℂ` Kummer `ℓ`-th root cover
#check @PartialLabeling
#check @partialLabelingMap
#check @partialLabelingNerve
#check @partialLabelingIncl
#check @partialLabelingAdjoinLast
#check @partialLabelingOnlyLast
#check @partialLabelingIncl_le_adjoinLast
#check @onlyLast_le_adjoinLast
#check @partialLabelingInclToAdjoinLast
#check @partialLabelingOnlyLastToAdjoinLast
#check @isEmpty_partialLabeling_of_isEmpty
#check @isEmpty_partialLabelingNerve_of_isEmpty
#check @partialLabelingAction
#check @not_fixed_partialLabeling_of_free
#check @isEmpty_partialLabelingNerve_fixedPoints
#check @affineLineOpenZero
#check @affineLineOpenNegOne
#check @affineLine_kummer_jointly_cover
#check @zero_not_mem_affineLineOpenZero
#check @neg_one_not_mem_affineLineOpenNegOne
#check @KummerCoverZero
#check @KummerCoverNegOne
#check @KummerTotalCover
#check @kummerTotalProj
#check @kummerTotalProj_surjective
#check @kummerPrimitiveRoot
#check @isPrimitiveRoot_kummerPrimitiveRoot
#check @kummerDeckZero
#check @kummerDeckNegOne
#check @kummerDeckZero_free
#check @kummerDeckZero_transitive
#check @kummerDeckNegOne_free
#check @kummerDeckNegOne_transitive
#check @KummerDetector
#check @kummerEvalMap
#check @isEmpty_kummerDetector_of_fixedPoint
#check @EtaleChartMillerDescent
#check @not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent

end PublicAPI.Chapter6.EtaleCompactGenerationObstruction
