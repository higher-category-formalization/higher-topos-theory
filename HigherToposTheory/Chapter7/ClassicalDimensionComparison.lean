module

public import HigherToposTheory.Chapter7.CoveringDimensionComparison
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# The three classical dimensions of separable metrizable spaces

[HTT Remark 7.2.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=756),
classical topological-space clause: on a separable metrizable space, covering, small
inductive, and large inductive dimension coincide in `WithBot ℕ∞`.
-/

public section

open TopologicalSpace

universe u

namespace HigherToposTheory

/-- Equality of the three numerical dimensions, with no additional finiteness, nonemptiness,
completeness, or comparison hypothesis. -/
theorem three_dimensions_of_separable_metrizable (X : Type u) [TopologicalSpace X]
    [MetrizableSpace X] [SeparableSpace X] :
    coveringDim X = smallInductiveDim X ∧ smallInductiveDim X = largeInductiveDim X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have eq := InductiveDimensionComparison.smallInductiveDim_eq_largeInductiveDim_separable_metrizable (X := X)
  exact ⟨le_antisymm ((coveringDim_le_largeInductiveDim X).trans_eq eq.symm)
    CoveringDimensionComparison.smallInductiveDim_le_coveringDim_separable_metrizable, eq⟩

end HigherToposTheory
