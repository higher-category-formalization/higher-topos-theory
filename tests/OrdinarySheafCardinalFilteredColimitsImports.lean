module

import HigherToposTheory.Chapter6.OrdinarySheafCardinalFilteredColimits

/-!
Import and cross-module visibility regression check for
`HigherToposTheory.Chapter6.OrdinarySheafCardinalFilteredColimits` (Hub `#4089`).
-/

open CategoryTheory
open HigherToposTheory

namespace HigherToposTheory.OrdinarySheafCardinalFilteredColimitsImportsTest

def exportedDeclarations : List Lean.Name :=
  [``OrdinarySheafCardinalFilteredColimits.lift_varying_type_colimit_family,
    ``OrdinarySheafCardinalFilteredColimits.equalize_varying_type_colimit_family_iff,
    ``OrdinarySheafCardinalFilteredColimits.lift_finite_varying_type_colimit_family,
    ``OrdinarySheafCardinalFilteredColimits.equalize_finite_varying_type_colimit_family_iff,
    ``OrdinarySheafCardinalFilteredColimits.arrowEquivSigmaHom,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_arrow_iff_sigma_hom,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_ob_of_arrow,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_arrow_iff_ob_and_sigma_hom,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_arrow_iff_ob_and_forall_hom,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_arrow_of_lift_mk_lt,
    ``OrdinarySheafCardinalFilteredColimits.PresieveIndex,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_presieveIndex,
    ``OrdinarySheafCardinalFilteredColimits.CompatibilityIndex,
    ``OrdinarySheafCardinalFilteredColimits.hasCardinalLT_compatibilityIndex,
    ``OrdinarySheafCardinalFilteredColimits.isSheafFor_of_pointwise_isColimit,
    ``OrdinarySheafCardinalFilteredColimits.isSheaf_of_pointwise_isColimit,
    ``OrdinarySheafCardinalFilteredColimits.isSheaf_of_isColimit,
    ``OrdinarySheafCardinalFilteredColimits.isSheaf_of_isColimit_of_ob_and_hom_lt,
    ``OrdinarySheafCardinalFilteredColimits.createsColimit_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.createsColimitsOfShape_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimitsOfShape_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimit_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.nonempty_isColimit_sheafToPresheaf_iff,
    ``OrdinarySheafCardinalFilteredColimits.isCardinalAccessible_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.isCardinalAccessible_sheafToPresheaf_of_ob_and_hom_lt,
    ``OrdinarySheafCardinalFilteredColimits.exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.isAccessible_sheafToPresheaf,
    ``OrdinarySheafCardinalFilteredColimits.small_arrow_of_small_and_locallySmall,
    ``OrdinarySheafCardinalFilteredColimits.isAccessible_sheafToPresheaf_small,
    ``OrdinarySheafCardinalFilteredColimits.isAccessible_sheafToPresheaf_max,
    ``OrdinarySheafCardinalFilteredColimits.hasSheafify_type_of_small_arrow,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimitsOfShape_presheafToSheaf,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimitsOfShape_sheafification,
    ``OrdinarySheafCardinalFilteredColimits.isCardinalAccessible_sheafification,
    ``OrdinarySheafCardinalFilteredColimits.isAccessible_sheafification,
    ``OrdinarySheafCardinalFilteredColimits.isAccessible_sheafification_small,
    ``OrdinarySheafCardinalFilteredColimits.isSheaf_of_isColimit_of_finCategory,
    ``OrdinarySheafCardinalFilteredColimits.createsColimitsOfShape_sheafToPresheaf_of_finCategory,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimitsOfShape_sheafToPresheaf_of_finCategory,
    ``OrdinarySheafCardinalFilteredColimits.preservesColimitsOfShape_sheafification_of_finCategory]

theorem arrowEquivSigmaHom_apply {C : Type} [SmallCategory C] (a : Arrow C) :
    OrdinarySheafCardinalFilteredColimits.arrowEquivSigmaHom C a = ⟨a.left, a.right, a.hom⟩ :=
  rfl

end HigherToposTheory.OrdinarySheafCardinalFilteredColimitsImportsTest
