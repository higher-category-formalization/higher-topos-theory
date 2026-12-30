module

import HigherToposTheory
import HigherToposTheory.Chapter4.DerivedConeMappingTests
import HigherToposTheory.Chapter4.StrictEnrichedConeNerve

open HigherToposTheory

example : List Lean.Name :=
  [``isHomotopyLimit_contravariantHom_of_projectiveColimit,
   ``isHomotopyLimit_covariantHom_of_injectiveHomotopyLimit,
   ``StrictEnrichedCocone.nerve_base,
   ``StrictEnrichedCocone.nerve_apex,
   ``StrictEnrichedCocone.nerve_postcompose,
   ``StrictEnrichedCocone.leg_heq_of_nerve_eq,
   ``StrictEnrichedCocone.homLimitComparison_projection,
   ``StrictEnrichedCocone.ExhibitsHomotopyColimit,
   ``SimplicialPresheaf.strictLimitHomEquiv,
   ``StrictEnrichedCone.nerve_base,
   ``StrictEnrichedCone.nerve_apex,
   ``StrictEnrichedCone.leg_heq_of_nerve_eq,
   ``StrictEnrichedCone.ExhibitsHomotopyLimit]
