module

import HigherToposTheory

example : List Lean.Name :=
  [ ``HigherToposTheory.sliceSimplicialCategory,
    ``HigherToposTheory.rightFibrationProperty,
    ``HigherToposTheory.RFib,
    ``HigherToposTheory.RFib.mem_iff,
    ``HigherToposTheory.RFib.mem_overMk_iff,
    ``HigherToposTheory.RFib.mk,
    ``HigherToposTheory.RFib.ofRightFibrations,
    ``HigherToposTheory.RFib.isRightFibration,
    ``HigherToposTheory.RFib.inclusion,
    ``HigherToposTheory.RFib.fullyFaithfulInclusion,
    ``HigherToposTheory.RFib.simplicialCategory,
    ``HigherToposTheory.RFib.sHom_eq,
    ``HigherToposTheory.RFib.homEquiv'_apply,
    ``HigherToposTheory.RFib.inclusionEnriched,
    ``HigherToposTheory.RFib.sHomIsoSectionSpace,
    ``HigherToposTheory.RFib.kanComplex_sHom,
    ``HigherToposTheory.RFib.quasicategory_simplicialNerve,
    ``HigherToposTheory.RFib.mem_of_isFibrant,
    ``HigherToposTheory.RFib.isFibrant_of_mem,
    ``HigherToposTheory.RFib.isFibrant,
    ``HigherToposTheory.RFib.isCofibrant,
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
    ``HigherToposTheory.RFib.mem_iff_of_iso,
    ``HigherToposTheory.RFib.mem_of_isPullback,
    ``HigherToposTheory.RFib.mem_pullback,
    ``HigherToposTheory.RFib.pullback,
    ``HigherToposTheory.RFib.pullback_obj_obj,
    ``HigherToposTheory.RFib.pullback_comp_inclusion,
    ``HigherToposTheory.RFib.pullback_map_hom,
    ``HigherToposTheory.RFib.pullbackEnriched,
    ``HigherToposTheory.RFib.pullbackEnriched_map_zero,
    ``HigherToposTheory.RFib.pullbackNerveMap ]

open CategoryTheory HigherToposTheory SSet
open scoped SimplicialUnstraightening

-- Verify definitional compatibility of the simplicial category enrichment with
-- `rightFibrationSliceEnrichment` and Mathlib's full-subcategory instance.
example (S : SSet.{u}) :
    (RFib.simplicialCategory S).toEnrichedCategory = rightFibrationSliceEnrichment S :=
  rfl

example (S : SSet.{u}) : (SimplicialNerve (RFib S)).Quasicategory :=
  inferInstance

