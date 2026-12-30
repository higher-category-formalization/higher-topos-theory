module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- WielandExactPoint
example : List Lean.Name :=
  [``WielandProfiniteSite.wielandProjectionTower,
    ``WielandProfiniteSite.wielandProjectionTower_cover,
    ``WielandProfiniteSite.wielandProjectionPoint,
    ``WielandProfiniteSite.discreteIntegralUnderlyingAbelian,
    ``WielandProfiniteSite.abelianStalkUnderlyingAbelian,
    ``WielandProfiniteSite.abelianStalkUnderlyingAbelian_map_ι,
    ``WielandProfiniteSite.abelianStalkPointCocone,
    ``WielandProfiniteSite.isColimit_abelianStalkPointCocone,
    ``WielandProfiniteSite.abelianStalkPointIso,
    ``WielandProfiniteSite.abelianStalkPointIso_hom_ι,
    ``WielandProfiniteSite.abelianStalkUnderlyingPointIso,
    ``WielandProfiniteSite.abelianStalkUnderlyingAbelian_preservesFiniteLimits,
    ``WielandProfiniteSite.abelianStalkUnderlyingAbelian_preservesFiniteColimits,
    ``WielandProfiniteSite.abelianStalkUnderlyingAbelian_map_shortExact]
