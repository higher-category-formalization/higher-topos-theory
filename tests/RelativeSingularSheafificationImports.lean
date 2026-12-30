module

import HigherToposTheory.Chapter7.RelativeSingularSheafificationMapping

/-!
Import and public-exposure check for the relative sheafification.
-/

namespace HigherToposTheory.Tests

def relativeSingularSheafificationExports : List Lean.Name :=
  [ ``HigherToposTheory.RelativeSingularSheafification.simplicialGeometricWeakEquivalences_of_local_cylinder_lifting,
    ``HigherToposTheory.RelativeSingularSheafification.IsHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_singReal,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_kanValues,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_weakEquivalence,
    ``HigherToposTheory.RelativeSingularSheafification.isHomotopySheaf_iff_of_localizationIso,
    ``HigherToposTheory.RelativeSingularSheafification.isWeaklyContractible_bot_of_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_unit_of_isHomotopySheaf_paracompactOpens,
    ``HigherToposTheory.RelativeSingularSheafification.isWeakEquivalence_relativeRealization_derivedCounit,
    ``HigherToposTheory.RelativeSingularSheafification.isIso_derivedCounit_relativeRealization,
    ``HigherToposTheory.RelativeSingularSheafification.fullyFaithful_rightDerived_relativeRealization,
    ``HigherToposTheory.RelativeSingularSheafification.mem_essImage_rightDerived_iff_isHomotopySheaf,
    ``HigherToposTheory.RelativeSingularSheafification.relativeRealization_unit_sheafification,
    ``HigherToposTheory.RelativeSingularSheafification.relativeRealization_unit_sheafification_paracompactOpens,
    ``HigherToposTheory.RelativeSingularSheafification.unit_mappingSpace_local,
    ``HigherToposTheory.RelativeSingularSheafification.homotopySheafObjects,
    ``HigherToposTheory.RelativeSingularSheafification.isLocalizationMorphism_of_unit,
    ``HigherToposTheory.RelativeSingularSheafification.exists_edge_isLocalizationMorphism_unit,
    ``HigherToposTheory.RelativeSingularSheafification.relativeSheafUnitWeakEquivalence ]

end HigherToposTheory.Tests
