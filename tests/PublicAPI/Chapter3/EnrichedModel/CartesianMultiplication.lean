module

import HigherToposTheory

-- Conditions (i), (iii) and (iv) and the generators of HTT Proposition A.3.6.15 for `Cat_S`,
-- as used in the proof of HTT Proposition A.3.6.16
example : List Lean.Name :=
  [``HigherToposTheory.EnrichedModel.EnrichedTensor.projFst,
    ``HigherToposTheory.EnrichedModel.EnrichedTensor.projSnd,
    ``HigherToposTheory.EnrichedModel.EnrichedTensor.pair,
    ``HigherToposTheory.EnrichedModel.tensorFst,
    ``HigherToposTheory.EnrichedModel.tensorSnd,
    ``HigherToposTheory.EnrichedModel.tensorLift,
    ``HigherToposTheory.EnrichedModel.tensorLift_fst_snd,
    ``HigherToposTheory.EnrichedModel.tensor_hom_ext,
    ``HigherToposTheory.EnrichedModel.tensorMap_fst,
    ``HigherToposTheory.EnrichedModel.tensorMap_snd,
    ``HigherToposTheory.EnrichedModel.tensorFan,
    ``HigherToposTheory.EnrichedModel.isLimitTensorFan,
    ``HigherToposTheory.EnrichedModel.prodIsoTensorObj,
    ``HigherToposTheory.EnrichedModel.prod_lift_comp_prodIsoTensorObj,
    ``HigherToposTheory.EnrichedModel.prod_map_id_comp_prodIsoTensorObj,
    ``HigherToposTheory.isProjectivelyCofibrant_iff_projectivelyCofibrant,
    ``HigherToposTheory.IsHomotopyColimit.modelIsHomotopyColimit,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.isLocallyPresentable_enrichedCat,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.enrichedModel_exists_rlpGenerators,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_prod_map_id,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.weakEquivalence_prod_map_id_left,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.presentsHomotopyProduct_prod,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.presentsHomotopyProduct_tensor,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.presentsHomotopyProduct_tensorLocalization,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.multiplicationPreservesHomotopyColimits,
    ``HigherToposTheory.EnrichedModel.IsExcellentModelCategory.multiplicationPreservesHomotopyColimitsForAll]
