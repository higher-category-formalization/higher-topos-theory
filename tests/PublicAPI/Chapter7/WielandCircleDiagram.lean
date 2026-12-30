module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- WielandCircleDiagram
example : List Lean.Name :=
  [``WielandProfiniteSite.wielandCircle,
    ``WielandProfiniteSite.wielandCircle_period_pos,
    ``WielandProfiniteSite.wielandCircle_period_ne_zero,
    ``WielandProfiniteSite.circleProjection,
    ``WielandProfiniteSite.circleProjection_coe,
    ``WielandProfiniteSite.continuous_circleProjection,
    ``WielandProfiniteSite.circleProjection_surjective,
    ``WielandProfiniteSite.circleProjection_refl,
    ``WielandProfiniteSite.circleProjection_comp,
    ``WielandProfiniteSite.circleTranslation,
    ``WielandProfiniteSite.circleTranslation_natCast,
    ``WielandProfiniteSite.circleTranslation_apply,
    ``WielandProfiniteSite.circleTranslation_injective,
    ``WielandProfiniteSite.circleProjection_translation,
    ``WielandProfiniteSite.circleProjection_isCoveringMap,
    ``WielandProfiniteSite.wielandCircleFunctor,
    ``WielandProfiniteSite.wielandCircleFunctor_map_apply,
    ``WielandProfiniteSite.wielandCircleFunctor_map_proj,
    ``WielandProfiniteSite.wielandCircleFunctor_map_isCoveringMap]
