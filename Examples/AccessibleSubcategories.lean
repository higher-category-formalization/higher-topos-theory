module

import HigherToposTheory.Chapter1.AccessibleSubcategories
import Mathlib.CategoryTheory.Limits.Preorder

open CategoryTheory Limits

namespace HigherToposTheory

/-- The full subcategory of subsets of `Bool` contained in the false singleton. -/
private def subsetsOfFalse : ObjectProperty (Set Bool) :=
  fun X ↦ X ⊆ {false}

local instance : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩

private theorem subsetsOfFalse_accessible :
    IsKappaAccessibleSubcategory subsetsOfFalse Cardinal.aleph0.{0} := by
  refine ⟨fun J _ _ ↦ ⟨?_⟩, ⟨subsetsOfFalse, inferInstance, le_rfl, ?_⟩⟩
  · rintro X ⟨p⟩
    let c : Cocone p.diag :=
      { pt := {false}
        ι :=
          { app := fun j ↦ homOfLE (p.prop_diag_obj j)
            naturality := fun _ _ _ ↦ Subsingleton.elim _ _ } }
    exact leOfHom (p.isColimit.desc c)
  · intro X hX
    exact ⟨PUnit, inferInstance, isCardinalFiltered_of_hasTerminal PUnit Cardinal.aleph0,
      ⟨{ toColimitPresentation := ColimitPresentation.self X,
         prop_diag_obj := fun _ ↦ hX }⟩⟩

example : IsAccessibleSubcategory.{0} subsetsOfFalse :=
  ⟨Cardinal.aleph0, inferInstance, subsetsOfFalse_accessible⟩

private def emptyToFalse : (∅ : Set Bool) ⟶ {false} :=
  homOfLE (Set.empty_subset _)

example : subsetsOfFalse ∅ ∧ subsetsOfFalse {false} ∧ ¬ subsetsOfFalse Set.univ ∧
    ¬ IsIso emptyToFalse := by
  refine ⟨Set.empty_subset _, le_rfl, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion (Set.mem_singleton_iff.mp (h (Set.mem_univ true)))
  · intro h
    exact Set.notMem_empty false (leOfHom (inv emptyToFalse) (by simp))

end HigherToposTheory
