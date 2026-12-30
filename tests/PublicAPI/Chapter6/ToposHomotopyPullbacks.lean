module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 6.3.2.2 small-descent adapter and Giraud axioms for homotopy pullbacks of ∞-topoi
example : List Lean.Name :=
  [``isCartesianTransformation_iff_of_joyalHomotopyCartesian,
    ``isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian,
    ``hasDisjointCoproducts_of_joyalHomotopyCartesian,
    ``admitsSmallColimits_of_joyalHomotopyCartesian,
    ``isColimitDiagram_iff_of_joyalHomotopyCartesian,
    ``admitsFiniteLimits_of_joyalHomotopyCartesian,
    ``isLimitDiagram_iff_of_joyalHomotopyCartesian,
    ``isCartesianFibration_arrowEndpoint_of_joyalHomotopyCartesian,
    ``isCartesianTransformation_iff_of_joyalHomotopyCartesian_topos,
    ``isColimitDiagram_iff_isCartesianTransformation_of_joyalHomotopyCartesian_topos,
    ``hasSmallUniversalColimits_and_hasCartesianArrowPushouts_of_joyalHomotopyCartesian,
    ``hasSmallUniversalColimits_of_joyalHomotopyCartesian,
    ``hasCartesianArrowPushouts_of_joyalHomotopyCartesian,
    ``hasDisjointCoproducts_of_joyalHomotopyCartesian_topos,
    ``admitsSmallColimits_pullback_topos,
    ``admitsFiniteLimits_pullback_topos,
    ``isCartesianFibration_arrowEndpoint_pullback_topos,
    ``isColimitDiagram_iff_isCartesianTransformation_pullback_topos,
    ``hasSmallUniversalColimits_pullback_topos,
    ``hasCartesianArrowPushouts_pullback_topos,
    ``hasDisjointCoproducts_pullback_topos]
