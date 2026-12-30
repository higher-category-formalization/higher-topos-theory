import HigherToposTheory.Chapter7.ClassicalDimensionComparison

open HigherToposTheory TopologicalSpace

universe u

namespace ClassicalDimensionComparisonExamples

-- No dimension bound or auxiliary inequality is supplied, including at higher universes.
example (X : Type u) [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] :
    coveringDim X = largeInductiveDim X :=
  let eq := three_dimensions_of_separable_metrizable X
  eq.1.trans eq.2

-- The empty space is assigned bottom, not finite dimension zero.
example : coveringDim Empty = ⊥ ∧ smallInductiveDim Empty = ⊥ ∧ largeInductiveDim Empty = ⊥ := by
  have h := three_dimensions_of_separable_metrizable Empty
  have h₀ := (coveringDim_eq_bot_iff Empty).mpr inferInstance
  exact ⟨h₀, h.1.symm.trans h₀, (h.1.trans h.2).symm.trans h₀⟩

end ClassicalDimensionComparisonExamples
