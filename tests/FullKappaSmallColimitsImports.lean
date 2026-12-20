module

import HigherToposTheory.Chapter4.FullKappaSmallColimits

/-! The narrow import exposes the skeletal diagram and the full existence theorem. -/

open HigherToposTheory

example : List Lean.Name :=
  [ ``natSkeletalDiagram
  , ``natSkeletalCocone_ι_app
  , ``isColimit_natSkeletalCocone
  , ``isWeaklyContractible_nerve_simplexLiftCategory_natSkeletalDiagram
  , ``simplicialGeometricWeakEquivalences_degenerateLift_natSkeletalDiagram
  , ``isRightAnodyne_nerveInclusion_natSkeletalDiagram
  , ``exists_skeletalDecomposition_colimit_of_natSpine
  , ``exists_isColimitDiagram_of_admitsKappaSmallCoproducts_of_aleph0_lt
  , ``exists_isColimitDiagram_of_admitsKappaSmallCoproducts
  , ``isKappaClosed_of_admitsKappaSmallCoproducts
  ]
