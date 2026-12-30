module

import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter7.CoherentGlobalSections
import HigherToposTheory.Chapter7.HypercompleteGlobalSections
import HigherToposTheory.Chapter7.SmallestNeighborhoodsHypercomplete

/-!
# Hypercomplete sheaves and filtered colimits

1. Let `S` be the three-point space of HTT Counterexample 6.5.4.5. All sheaves of spaces on `S` are
   hypercomplete, because the subsets `{generic}`, `{generic, left}` and `{generic, right}` are
   smallest neighbourhoods. For the product `S^ℕ` this is wrong.
2. The colimit of a sequence of hypercomplete sheaves on `S^ℕ`, formed in all sheaves, need not be
   hypercomplete: the inclusion of the hypercomplete sheaves does not commute with filtered
   colimits. Otherwise the global sections of hypercomplete sheaves would commute with them, since
   the global sections of all sheaves do.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace ThreePointSpace
open scoped Simplicial

namespace HigherToposTheory.Examples.HypercompleteGlobalSections

/-- The smallest neighbourhoods of the three points. -/
def nhd (t : ThreePointSpace.{0}) : Opens ThreePointSpace.{0} where
  carrier := {generic, t}
  is_open' := by
    cases t
    · have h : ({generic, generic} : Set ThreePointSpace.{0}) =
          {generic, left} ∩ {generic, right} := by
        ext t
        cases t <;> simp
      exact h ▸ isOpen_generic_left.inter isOpen_generic_right
    exacts [isOpen_generic_left, isOpen_generic_right]

theorem mem_nhd (t : ThreePointSpace.{0}) : t ∈ nhd t := .inr rfl

theorem nhd_le {t : ThreePointSpace.{0}} {U : Opens ThreePointSpace.{0}} (ht : t ∈ U) :
    nhd t ≤ U := by
  rintro s (rfl | rfl)
  exacts [generic_mem_of_isOpen U.2 ht, ht]

/-- All sheaves of spaces on the three-point space are hypercomplete. -/
example : hypercompletion (sheavesOfSpace (ULift.{1} ThreePointSpace.{0}) spaces.{0} :
    SSet.{1}) = ⊤ := by
  refine hypercompletion_eq_top_of_smallest_nhds (B := Set.range nhd)
    (Opens.isBasis_iff_nbhd.2 fun {U x} hx ↦ ⟨_, ⟨x, rfl⟩, mem_nhd x, nhd_le hx⟩) ?_ ?_
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    by_cases h : a = b
    · exact ⟨a, h ▸ (inf_idem _).symm⟩
    · refine ⟨generic, le_antisymm (nhd_le ⟨.inl rfl, .inl rfl⟩) ?_⟩
      rintro s ⟨hs | hs, hs' | hs'⟩
      exacts [.inl hs, .inl hs, .inl hs', (h (hs.symm.trans hs')).elim]
  · rintro _ ⟨t, rfl⟩
    exact ⟨t, mem_nhd t, fun _ ↦ nhd_le⟩

/-- The inclusion of the hypercomplete sheaves into all sheaves on the product of countably many
copies of the three-point space does not commute with filtered colimits. -/
example : ¬ IsSmallKappaContinuous.{1, 0, 0} (hypercompletionInclusion
    (sheavesOfSpace (ULift.{1} Sequences.{0}) spaces.{0}).toSSet) Cardinal.aleph0 := fun h ↦
  not_isSmallKappaContinuous_hypercompletion_sequences.{0}
    { domain := h.domain
      codomain := inferInstance
      preserves_colimit := fun hK c hc ↦ by
        have hΓ := (isSmallKappaContinuous_sheafGlobalSections_ulift.{0, 0}
          Sequences.{0}).preserves_colimit hK _ (h.preserves_colimit hK c hc)
        exact (congrArg IsColimitDiagram (Category.assoc c _ _)).mp hΓ }

end HigherToposTheory.Examples.HypercompleteGlobalSections
