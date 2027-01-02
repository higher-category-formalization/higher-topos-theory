module

import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentRank
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod

open HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

namespace HigherToposTheory.AdjointFunctorCategories.Examples.MovingPivot

private def chain : Finset (Vertex 2) := {(1, 1), (1, 2), (0, 2)}

private theorem chainOff : OffRow chain where
  nested := by
    change ∀ x ∈ chain, ∀ y ∈ chain,
      (y.1 ≤ x.1 ∧ x.2 ≤ y.2) ∨ (x.1 ≤ y.1 ∧ y.2 ≤ x.2)
    decide
  valid := by decide
  full := by
    change ∀ i, i ∈ chain.image Prod.fst ∪ chain.image Prod.snd
    decide
  off := by decide

theorem actual_offRow_erase :
    chainOff.pivot = (1, 2) ∧ (1, 2) ∈ chain ∧
      OffRow (chain.erase (1, 2)) := by
  have hp : chainOff.pivot = (1, 2) := by decide
  refine ⟨hp, by decide, ?_⟩
  simpa only [hp] using chainOff.erase_pivot

theorem diagonal_step_and_absent_cases :
    intervalChainSupport (({(1, 1), (0, 1)} : Finset (Vertex 1)).erase (1, 1)) =
      intervalChainSupport ({(1, 1), (0, 1)} : Finset (Vertex 1)) ∧
    intervalChainSupport (({(1, 1), (0, 2)} : Finset (Vertex 2)).erase (1, 2)) =
      intervalChainSupport ({(1, 1), (0, 2)} : Finset (Vertex 2)) := by
  constructor
  · exact intervalChainSupport_erasePivot (m := (1 : Fin 2)) (k := 0) (j := 1)
      (by decide) (by decide) (by decide)
  · exact intervalChainSupport_erasePivot (m := (1 : Fin 3)) (k := 0) (j := 2)
      (by decide) (by decide) (by decide)

theorem missing_left_endpoint_control :
    intervalChainSupport (({(1, 2), (0, 2)} : Finset (Vertex 2)).erase (1, 2)) ≠
      intervalChainSupport ({(1, 2), (0, 2)} : Finset (Vertex 2)) := by
  intro h
  have h₁ : (1 : Fin 3) ∈ intervalChainSupport
      ({(1, 2), (0, 2)} : Finset (Vertex 2)) := by
    change (1 : Fin 3) ∈ ({(1, 2), (0, 2)} : Finset (Vertex 2)).image Prod.fst ∪
      ({(1, 2), (0, 2)} : Finset (Vertex 2)).image Prod.snd
    decide
  have h₂ : (1 : Fin 3) ∉ intervalChainSupport
      (({(1, 2), (0, 2)} : Finset (Vertex 2)).erase (1, 2)) := by
    change (1 : Fin 3) ∉ (({(1, 2), (0, 2)} : Finset (Vertex 2)).erase (1, 2)).image Prod.fst ∪
      (({(1, 2), (0, 2)} : Finset (Vertex 2)).erase (1, 2)).image Prod.snd
    decide
  exact h₂ (h.symm ▸ h₁)

end HigherToposTheory.AdjointFunctorCategories.Examples.MovingPivot
