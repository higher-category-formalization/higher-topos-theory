module

import HigherToposTheory.Chapter2.FibrationClasses

/-!
Narrow-import checks for HTT Remark 2.0.0.5. The module alone exports the eight implications,
the five witnesses of non-reversibility and the categorical-fibration test through which the
(co)Cartesian arrows pass.
-/

open CategoryTheory HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

-- A right fibration passes the Book categorical-fibration test over an arbitrary base,
-- and so is an inner fibration.
example {X S : SSet.{u}} {p : X ⟶ S} (hp : IsRightFibration p) : InnerFibration p :=
  SimplicialMap.IsCategoricalFibration.innerFibration hp.isCartesianFibration.isCategoricalFibration

-- The empty simplicial set over the point is a left fibration without a section.
example : IsLeftFibration (boundary.{u} 0).ι ∧ ¬ trivialKanFibrations (boundary.{u} 0).ι :=
  ⟨isLeftFibration_of_fibration fibrationClasses_converses_fail.1.1,
    fibrationClasses_converses_fail.1.2⟩

example : List Lean.Name :=
  [``isLeftFibration_of_fibration,
    ``isRightFibration_of_fibration,
    ``IsLeftFibration.isCocartesianFibration,
    ``IsRightFibration.isCartesianFibration,
    ``IsCocartesianFibration.categoricalFibrations_of_arbitrary_base,
    ``IsCartesianFibration.isCategoricalFibration,
    ``IsCocartesianFibration.isCategoricalFibration,
    ``fibrationClasses_implications,
    ``fibrationClasses_converses_fail]
