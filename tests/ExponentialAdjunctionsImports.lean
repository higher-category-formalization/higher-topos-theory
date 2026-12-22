module

import HigherToposTheory.Chapter5.ExponentialAdjunctions

/-! The module on adjunctions between functor ∞-categories gives its public names. -/

open HigherToposTheory

example : List Lean.Name :=
  [``AdjunctionUnitTransformation.postcompose, ``AdjunctionUnitTransformation.postcompose_component,
    ``AdjunctionUnitTransformation.postcompose_postcompose_component,
    ``AdjunctionUnitTransformation.postcompose_component_pre,
    ``AdjunctionUnitTransformation.HasPointwiseCounit,
    ``AdjunctionUnitTransformation.IsUnit.hasPointwiseCounit,
    ``AdjunctionUnitTransformation.HasPointwiseCounit.postcompose,
    ``AdjunctionUnitTransformation.HasPointwiseCounit.exists_adjunction,
    ``AdjunctionUnitTransformation.exists_adjunction_postcompose]
