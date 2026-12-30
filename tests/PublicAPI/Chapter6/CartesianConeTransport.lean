module

import HigherToposTheory

-- CartesianConeTransport (toward the comparison step of HTT 6.3.3.6)
example : List Lean.Name :=
  [``HigherToposTheory.CartesianConeTransport.isPullback_flatMapOverPrecomp,
    ``HigherToposTheory.CartesianConeTransport.trivialKanFibrations_toF,
    ``HigherToposTheory.CartesianConeTransport.trivialKanFibrations_toΓ,
    ``HigherToposTheory.CartesianConeTransport.hasSimplicialHomotopyInverse_resF,
    ``HigherToposTheory.CartesianConeTransport.isLeftFibration_fatFiberPost]
