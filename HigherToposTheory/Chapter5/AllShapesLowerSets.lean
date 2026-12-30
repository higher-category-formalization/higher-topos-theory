module

public import HigherToposTheory.Chapter5.AllShapesPosetMaps
public import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.UpperLower.CompleteLattice

/-! The principal lower sets freely generate the complete join lattice used for
the fixed-universe all-shapes case of HTT Corollary 5.3.6.10. -/

public section

open CategoryTheory SSet

universe u v

namespace HigherToposTheory.AllShapes

variable {P : Type u} [PartialOrder P] {Q : Type v} [CompleteLattice Q]

/-- The order map sending each vertex class to its principal lower set. -/
@[expose] def principalLowerSet : P →o LowerSet P where
  toFun := LowerSet.Iic
  monotone' := fun _ _ h _ hx ↦ hx.trans h

@[simp] theorem principalLowerSet_apply (a : P) : principalLowerSet a = LowerSet.Iic a := rfl

/-- Extend a monotone map by taking its supremum on a lower set. -/
noncomputable def lowerSetExtension (f : P →o Q) : LowerSet P →o Q where
  toFun U := ⨆ a : U, f a.val
  monotone' := fun _ V h ↦ iSup_le fun a ↦ le_iSup_of_le (⟨a.val, h a.property⟩ : V) le_rfl

@[simp]
theorem lowerSetExtension_principal (f : P →o Q) (a : P) :
    lowerSetExtension f (principalLowerSet a) = f a :=
  le_antisymm (iSup_le fun b ↦ f.monotone b.property)
    (le_iSup_of_le (⟨a, le_rfl⟩ : principalLowerSet a) le_rfl)

/-- The extension preserves all joins, including the empty one. -/
theorem lowerSetExtension_sSup (f : P →o Q) (S : Set (LowerSet P)) :
    lowerSetExtension f (sSup S) = sSup (lowerSetExtension f '' S) := by
  apply le_antisymm
  · apply iSup_le
    intro a
    obtain ⟨U, hU, ha⟩ := LowerSet.mem_sSup_iff.1 a.property
    exact (le_iSup_of_le (⟨a.val, ha⟩ : U) le_rfl).trans (le_sSup (s := lowerSetExtension f '' S) ⟨U, hU, rfl⟩)
  · exact sSup_le fun _ ⟨U, hU, he⟩ ↦ he ▸ (lowerSetExtension f).monotone (le_sSup hU)

private theorem sSup_principalLowerSets (U : LowerSet P) :
    sSup (principalLowerSet '' (U : Set P)) = U := by
  ext a
  constructor
  · intro ha
    obtain ⟨_, ⟨b, hb, rfl⟩, ha⟩ := LowerSet.mem_sSup_iff.1 ha
    exact U.lower ha hb
  · intro ha
    exact LowerSet.mem_sSup_iff.2 ⟨_, ⟨a, ha, rfl⟩, le_rfl⟩

/-- A supremum-preserving map is determined, with pointwise order, by its
values on principal lower sets. -/
theorem le_iff_le_principal {f g : LowerSet P →o Q}
    (hf : ∀ S, f (sSup S) = sSup (f '' S)) :
    f ≤ g ↔ ∀ a, f (principalLowerSet a) ≤ g (principalLowerSet a) := by
  refine ⟨fun h a ↦ h _, fun h U ↦ ?_⟩
  conv_lhs => rw [← sSup_principalLowerSets U, hf]
  apply sSup_le
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact (h a).trans (g.monotone (fun b hb ↦ U.lower hb ha))

end HigherToposTheory.AllShapes
