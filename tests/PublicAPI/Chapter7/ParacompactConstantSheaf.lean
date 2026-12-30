module

import HigherToposTheory

-- HTT Theorem 7.1.0.1 for paracompact spaces
example : List Lean.Name := [
  ``HigherToposTheory.paracompact_constantSheaf_equiv,
  ``HigherToposTheory.paracompact_constantSheaf_equiv_eq,
  ``HigherToposTheory.paracompact_constantSheaf_bijection,
  ``HigherToposTheory.paracompactConstantSheafIso,
  ``HigherToposTheory.paracompactConstantSheafIso_spec,
  ``HigherToposTheory.eq_paracompactConstantSheafIso_hom,
  ``HigherToposTheory.constantSectionsDirectImageHom,
  ``HigherToposTheory.pointSheafGlobalSectionsIso,
  ``HigherToposTheory.paracompact_homotopyClasses_equiv_pi0_globalSections,
  ``HigherToposTheory.homotopyClassesEquivOfIso,
  ``HigherToposTheory.constantSectionsSheafEdge,
  ``HigherToposTheory.isUniversalArrow_constantSectionsSheafEdge,
  ``HigherToposTheory.leftAdjointConstantSectionsIso,
  ``HigherToposTheory.leftAdjointConstantSectionsIso_spec,
  ``HigherToposTheory.isIso_homEquiv_symm_preimage_of_bijective,
  ``HigherToposTheory.bijective_homMk_comp_map_of_universalArrow,
  ``HigherToposTheory.ContinuousMapHomotopyClasses,
  ``HigherToposTheory.projectionToPoint,
  ``HigherToposTheory.constantSheafPullback,
  ``HigherToposTheory.isQuasicategoryLeftAdjoint_constantSheafPullback,
  ``HigherToposTheory.pointSheafFunctor,
  ``HigherToposTheory.sheafValue_pointSheafFunctor_top]
