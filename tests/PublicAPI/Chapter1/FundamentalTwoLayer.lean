module

import HigherToposTheory

-- The umbrella import alone must expose the square, cube, and truncation API.
example : List Lean.Name := [
  ``HigherToposTheory.FundamentalTwoLayer.squarePath,
  ``HigherToposTheory.FundamentalTwoLayer.pathSquare,
  ``HigherToposTheory.FundamentalTwoLayer.squaresEquivPaths,
  ``HigherToposTheory.FundamentalTwoLayer.squareClass,
  ``HigherToposTheory.FundamentalTwoLayer.squareClass_surjective,
  ``HigherToposTheory.FundamentalTwoLayer.nonempty_twoCell_iff,
  ``HigherToposTheory.FundamentalTwoLayer.cubeOfHomotopy,
  ``HigherToposTheory.FundamentalTwoLayer.homotopyOfCube,
  ``HigherToposTheory.FundamentalTwoLayer.squareClass_eq_iff_boundaryCube,
  ``HigherToposTheory.FundamentalTwoLayer.horizontal,
  ``HigherToposTheory.FundamentalTwoLayer.horizontal_square,
  ``HigherToposTheory.FundamentalTwoLayer.hcomp,
  ``HigherToposTheory.FundamentalTwoLayer.horizontal_interchange,
  ``HigherToposTheory.FundamentalTwoLayer.horizontal_id,
  ``HigherToposTheory.FundamentalTwoLayer.refl_class,
  ``HigherToposTheory.FundamentalTwoLayer.symm_class,
  ``HigherToposTheory.FundamentalTwoLayer.trans_class,
  ``HigherToposTheory.FundamentalTwoLayer.truncateMap,
  ``HigherToposTheory.FundamentalTwoLayer.truncation,
  ``HigherToposTheory.FundamentalTwoLayer.truncation_horizontal]
