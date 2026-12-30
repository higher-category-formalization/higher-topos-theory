module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter5.PresheafLeftAdjoint`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.PresheafLeftAdjoint.PrLObject,
    ``HigherToposTheory.PresheafLeftAdjoint.printedPresheavesPrL,
    ``HigherToposTheory.PresheafLeftAdjoint.prLHom,
    ``HigherToposTheory.PresheafLeftAdjoint.prLHomIso,
    ``HigherToposTheory.PresheafLeftAdjoint.kanComplex_prLHom,
    ``HigherToposTheory.PresheafLeftAdjoint.PresheafAdjunctionObj,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafAdjunctionSimplicial,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafAdjunctionTotal,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafAdjunctionTotal_quasicategory,
    ``HigherToposTheory.PresheafLeftAdjoint.essSmallToAdjunction,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafAdjunctionToLargeCat,
    ``HigherToposTheory.PresheafLeftAdjoint.prLObjProp,
    ``HigherToposTheory.PresheafLeftAdjoint.prLSub,
    ``HigherToposTheory.PresheafLeftAdjoint.prLSubToPrL,
    ``HigherToposTheory.PresheafLeftAdjoint.isReflectiveSubcategory_prLObjProp,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafReflector,
    ``HigherToposTheory.PresheafLeftAdjoint.isQuasicategoryLeftAdjoint_presheafReflector,
    ``HigherToposTheory.PresheafLeftAdjoint.isLocalizationFunctor_presheafReflector,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafReflectorChoiceSpace,
    ``HigherToposTheory.PresheafLeftAdjoint.trivialKanFibrations_presheafReflectorChoiceSpace,
    ``HigherToposTheory.PresheafLeftAdjoint.kanComplex_presheafReflectorChoiceSpace,
    ``HigherToposTheory.PresheafLeftAdjoint.isWeaklyContractible_presheafReflectorChoiceSpace,
    ``HigherToposTheory.PresheafLeftAdjoint.exists_unit_presheafReflector,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafEssSmallFunctor,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafFunctor,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafEssSmallToPrL,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafToPrL,
    ``HigherToposTheory.PresheafLeftAdjoint.exists_natural_unit_to_largeCatInfinity,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafEssSmallFunctor_obj_iso_printedPresheaves,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafFunctor_obj_iso_printedPresheaves,
    ``HigherToposTheory.PresheafLeftAdjoint.presheafToPrL_obj_iso_printedPresheaves,
    ``HigherToposTheory.PresheafLeftAdjoint.exists_categoricalEquivalence_presheafFunctor_obj_printedPresheaves ]
