module

import HigherToposTheory

open HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

example : List Lean.Name :=
  [``chartCompletion,
    ``chartDiscreteToCompleted_leg,
    ``chartDiscreteToCompleted_refinement,
    ``completedChartAugmentationCylinder_leg,
    ``completedChartAugmentation_coconeSquare]
