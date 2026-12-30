module

import HigherToposTheory

open HigherToposTheory

-- HTT Remarks 5.2.3.6 and 5.5.1.5: converses to adjoint limit/colimit preservation and
-- non-presentable ∞-categories
example : List Lean.Name := [
  ``AdjointPreservationConverse.exists_rightAdjoint_iff_preservesSmallColimits_of_isPresentable,
  ``AdjointPreservationConverse.exists_rightAdjoint_iff_preservesSmallColimits_of_isIndAccessible,
  ``AdjointPreservationConverse.isQuasicategoryLeftAdjoint_nerveMap_iff_galoisConnection,
  ``AdjointPreservationConverse.exists_rightAdjoint_nerve_iff_preservesSmallColimits,
  ``AdjointPreservationConverse.exists_leftAdjoint_nerve_iff_preservesSmallLimits,
  ``AdjointPreservationConverse.isLocallySmallQuasicategory_nerve_partialOrder,
  ``AdjointPreservationConverse.admitsSmallColimits_nerve_ordinal,
  ``AdjointPreservationConverse.admitsSmallLimits_nerve_ordinalDual,
  ``AdjointPreservationConverse.isColimitDiagram_toTerminal,
  ``AdjointPreservationConverse.isLimitDiagram_toTerminal,
  ``AdjointPreservationConverse.preservesSmallColimits_toTerminal,
  ``AdjointPreservationConverse.preservesSmallLimits_toTerminal,
  ``AdjointPreservationConverse.not_exists_rightAdjoint_nerve_ordinal_toTerminal,
  ``AdjointPreservationConverse.not_exists_leftAdjoint_nerve_ordinalDual_toTerminal,
  ``AdjointPreservationConverse.isLocallySmallQuasicategory_terminal,
  ``AdjointPreservationConverse.not_isPresentableQuasicategory_nerve_ordinal,
  ``AdjointPreservationConverse.not_isPresentableQuasicategory_nerve_nat]
