module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- WielandContinuousActions
example : List Lean.Name :=
  [``WielandProfiniteSite.topCatHasForget₂Self,
    ``WielandProfiniteSite.toTopAction,
    ``WielandProfiniteSite.toDiscreteActionObj,
    ``WielandProfiniteSite.toDiscreteAction,
    ``WielandProfiniteSite.fromDiscreteActionObj,
    ``WielandProfiniteSite.fromDiscreteAction,
    ``WielandProfiniteSite.discreteActionUnit,
    ``WielandProfiniteSite.discreteActionCounit,
    ``WielandProfiniteSite.continuousZpSetEquivDiscreteAction,
    ``WielandProfiniteSite.toDiscreteAction_smul,
    ``WielandProfiniteSite.toDiscreteAction_map_apply,
    ``WielandProfiniteSite.fromDiscreteAction_map_apply,
    ``WielandProfiniteSite.wielandSheafEquivDiscreteAction]
