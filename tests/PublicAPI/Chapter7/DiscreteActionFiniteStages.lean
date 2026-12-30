module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet

-- DiscreteActionFiniteStages
example : List Lean.Name :=
  [``FiniteInvariantStages.mathlibTopAction,
    ``FiniteInvariantStages.mathlibActionObj,
    ``FiniteInvariantStages.mathlibAction,
    ``FiniteInvariantStages.mathlibActionFunctor,
    ``FiniteInvariantStages.fromMathlibActionObj,
    ``FiniteInvariantStages.fromMathlibAction,
    ``FiniteInvariantStages.mathlibActionUnit,
    ``FiniteInvariantStages.mathlibActionCounit,
    ``FiniteInvariantStages.equivMathlibAction,
    ``FiniteInvariantStages.mathlibAction_apply,
    ``FiniteInvariantStages.fromMathlibAction_apply,
    ``FiniteInvariantStages.mathlibAction_map_apply,
    ``FiniteInvariantStages.fromMathlibAction_map_apply,
    ``FiniteInvariantStages.mathlibFiniteStages,
    ``FiniteInvariantStages.mathlibFiniteCocone,
    ``FiniteInvariantStages.mathlibFiniteCocone_ι_apply,
    ``FiniteInvariantStages.finite_mathlibFiniteStages,
    ``FiniteInvariantStages.isColimit_mathlibFiniteCocone,
    ``WielandProfiniteSite.wielandSheafEquivFiniteStageAction]
