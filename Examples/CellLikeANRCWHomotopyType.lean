module

import HigherToposTheory.Chapter7.CellLikeANRCWHomotopyType
import HigherToposTheory.Chapter7.CellLikeANRGeometry
import Mathlib.Analysis.Real.Cardinality

open HigherToposTheory Filter Set Topology TopologicalSpace
open scoped Simplicial

namespace Examples.CellLikeANRCWHomotopyType

section Nonseparable

local instance : TopologicalSpace ℝ := ⊥
local instance : DiscreteTopology ℝ := discreteTopology_bot _

-- Use the uncountable discrete space of real numbers. Its singleton partition supplies
-- the ANR property. A singleton is a compact neighborhood of each point.
example : (¬ SeparableSpace ℝ) ∧
    ∃ (K : SSet.{0}) (_ : K.KanComplex),
      Nonempty (ContinuousMap.HomotopyEquiv (⊤ : Opens ℝ) |K|) := by
  have : LocallyCompactSpace ℝ := ⟨fun x _ hs ↦
    ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton x),
      singleton_subset_iff.mpr (mem_of_mem_nhds hs), isCompact_singleton⟩⟩
  have hANR : IsAbsoluteNeighborhoodRetract ℝ := by
    refine CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_clopen_partition
      (fun x : ℝ ↦ {x}) (fun _ ↦ isOpen_discrete _) (fun _ _ h ↦ disjoint_singleton.mpr h)
      (by ext; simp) ?_
    intro x
    let : Unique ({x} : Set ℝ) :=
      ⟨⟨⟨x, mem_singleton x⟩⟩, fun y ↦ Subtype.ext (mem_singleton_iff.mp y.2)⟩
    exact CellLikeANRGeometry.isAbsoluteNeighborhoodRetract_of_homeomorph
      (isAbsoluteNeighborhoodRetract_of_tietzeExtension PUnit)
      (Homeomorph.homeomorphOfUnique ({x} : Set ℝ) PUnit)
  exact ⟨fun h ↦ (not_countable_iff.mpr (inferInstance : Uncountable ℝ))
    (separableSpace_iff_countable.mp h), openSubset_hasKanRealization_of_locallyCompact_anr hANR ⊤⟩

end Nonseparable

end Examples.CellLikeANRCWHomotopyType
