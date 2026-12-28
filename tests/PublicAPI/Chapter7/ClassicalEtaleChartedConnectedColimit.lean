import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite
open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``connectedEtaleColimitIsoPostnikov, ``actualClassicalColimitIsoPostnikov,
    ``chartedConnectedEtaleColimitIsoPostnikov, ``chartedConnectedEtaleColimitIsoPostnikov_natural]
