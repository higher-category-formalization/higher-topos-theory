module

import HigherToposTheory.Chapter7.GeometricMorphismImagePresentable

/-!
The module on the presentability of the image gives its public names and those of the modules on
filtered colimits of compact objects and on presentable full subcategories.
-/

open HigherToposTheory

example : List Lean.Name :=
  [``IsInfinityTopos.isPresentableQuasicategory,
    ``GeometricMorphism.isPresentableQuasicategory_image,
    ``GeometricMorphism.exists_imageObjects_eq_kappaFilteredColimitObjects,
    ``IsKappaAccessibleQuasicategory.exists_compact_family_and_finiteLimits,
    ``isStableUnderFiniteLimits_kappaFilteredColimitObjects,
    ``isStableUnderSmallColimits_kappaFilteredColimitObjects,
    ``kappaFilteredColimitObjects_colimitConeApex, ``kappaFilteredColimitObjects_apply,
    ``IsKappaCompactObject.exists_colimitDiagram_pullback,
    ``IsColimitDiagram.exists_colimitDiagram_pullback,
    ``isPresentableQuasicategory_fullSubcategory_of_isStableUnderSmallColimits,
    ``IsQuasicategoryLeftAdjoint.isKappaAccessibleQuasicategory,
    ``IsKappaCompactObject.of_isFullyFaithful,
    ``IsLocallySmallQuasicategory.of_isFullyFaithful]
