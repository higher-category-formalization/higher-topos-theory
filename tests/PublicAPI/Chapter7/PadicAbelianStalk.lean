module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- PadicAbelianStalk
example : List Lean.Name :=
  [``WielandProfiniteSite.abelianStalkDiagram,
    ``WielandProfiniteSite.abelianStalk,
    ``WielandProfiniteSite.underlyingSetSheaf,
    ``WielandProfiniteSite.abelianStalkSetCocone,
    ``WielandProfiniteSite.isColimit_abelianStalkSetCocone,
    ``WielandProfiniteSite.abelianStalkSetIso,
    ``WielandProfiniteSite.abelianStalkSetIso_hom_ι,
    ``WielandProfiniteSite.exists_abelianStalk_ι,
    ``WielandProfiniteSite.abelianStalkTranslation_natural,
    ``WielandProfiniteSite.abelianStalkTranslation,
    ``WielandProfiniteSite.abelianStalkTranslation_ι,
    ``WielandProfiniteSite.abelianStalkTranslation_zero,
    ``WielandProfiniteSite.abelianStalkTranslation_add,
    ``WielandProfiniteSite.abelianStalkSetIso_translation,
    ``WielandProfiniteSite.abelianStalkTopRep,
    ``WielandProfiniteSite.abelianStalkTopRep_apply,
    ``WielandProfiniteSite.abelianStalkDiscreteIntegralRep,
    ``WielandProfiniteSite.abelianStalkUnderlyingSetIso,
    ``WielandProfiniteSite.abelianStalkUnit,
    ``WielandProfiniteSite.abelianStalkUnit_app_val,
    ``WielandProfiniteSite.abelianStalkUnit_app_bijective,
    ``WielandProfiniteSite.abelianStalkUnitIso,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_essSurj,
    ``WielandProfiniteSite.discreteIntegralToAbelianSheaf_isEquivalence,
    ``WielandProfiniteSite.abelianSheafToDiscreteIntegralRep,
    ``WielandProfiniteSite.discreteIntegralRepEquivAbelianSheaf]
