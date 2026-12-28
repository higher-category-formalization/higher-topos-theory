import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``HasConnectedCover, ``hasConnectedCover_of_locallyConnected, ``connectedCovers_iff]
