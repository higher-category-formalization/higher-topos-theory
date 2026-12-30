module

import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
import HigherToposTheory.Chapter7.HypercompleteCompactObjects
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Subterminal sheaves which are not compact

Let `X = S^ℕ` be the space of HTT Counterexample 6.5.4.5, and let `U ⊆ X` be the open subset of all
sequences with a generic first point. The subterminal sheaf `s_U` is hypercomplete, and `U` is
compact. But `s_U` is not a compact object of the ∞-category of hypercomplete sheaves: all compact
objects are initial, and `s_U` has a section over the nonempty open subset `U`.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace ThreePointSpace
open LeanFormalizations.Quasicategories (IsInitial)
open scoped Simplicial

namespace HigherToposTheory.Examples.HypercompleteCompactObjects

private abbrev X : Type 1 := ULift.{1} Sequences.{0}

/-- The subterminal sheaf of an open subset, as a hypercomplete sheaf. -/
noncomputable def subterminal (U : Opens X) :
    (hypercompletion (sheavesOfSpace X spaces.{0}).toSSet).toSSet _⦋0⦌ :=
  ⟨openSubterminal U,
    (isInfinityTopos_sheavesOfSpace.{0} X).mem_hypercompletion_of_isTruncatedObject
      (isTruncatedObject_openSubterminal U)⟩

/-- The subterminal sheaf of a nonempty open subset is not initial. -/
theorem not_isInitial_subterminal {U : Opens X} (hU : (U : Set X).Nonempty) :
    ¬ IsInitial _ (subterminal U) := fun h ↦ by
  -- Otherwise it has a morphism to the subterminal sheaf of the empty set.
  obtain ⟨e, he₀, he₁⟩ := h.exists_hom (subterminal ⊥)
  let f : Edge (openSubterminal.{0} U) (openSubterminal.{0} ⊥) :=
    (Edge.mk e he₀ he₁).map (hypercompletionInclusion (sheavesOfSpace X spaces.{0}).toSSet)
  obtain ⟨s⟩ := nonempty_sheafSections_openSubterminal_iff.2 (le_refl U)
  exact (isEmpty_sheafSections_openSubterminal (fun h ↦ hU.not_subset_empty h)).false
    ((sheafSectionsMap f U).app _ s)

/-- The sequences with a generic first point. -/
def firstGeneric : Opens X where
  carrier := {t | t.down 0 = generic}
  is_open' := by
    have h : IsOpen ({generic} : Set ThreePointSpace.{0}) := by
      have h' : ({generic} : Set ThreePointSpace.{0}) = {generic, left} ∩ {generic, right} := by
        ext t
        cases t <;> simp
      exact h' ▸ isOpen_generic_left.inter isOpen_generic_right
    exact h.preimage (f := fun t : X ↦ t.down 0)
      ((continuous_apply 0).comp continuous_uliftDown)

example : ¬ IsCompactObject.{1, 0} (subterminal firstGeneric) := fun h ↦
  not_isInitial_subterminal ⟨ULift.up fun _ ↦ generic, rfl⟩
    (isInitial_of_isCompactObject_hypercompletion_sequences h)

/-- An initial object is compact, and no subterminal sheaf of a nonempty open subset is compact. -/
example {K : (hypercompletion (sheavesOfSpace X spaces.{0}).toSSet).toSSet _⦋0⦌}
    (hK : IsInitial _ K) (U : Opens X) (hU : (U : Set X).Nonempty) :
    IsCompactObject.{1, 0} K ∧ ¬ IsCompactObject.{1, 0} (subterminal U) :=
  ⟨isCompactObject_hypercompletion_sequences_iff.2 hK, fun h ↦
    not_isInitial_subterminal hU (isCompactObject_hypercompletion_sequences_iff.1 h)⟩

end HigherToposTheory.Examples.HypercompleteCompactObjects
