module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-! # The nine overlap cuts for the second square in degree four -/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private lemma cuts :
    (Finset.univ.filter fun I : Finset (Fin 7) ↦
      I.card = 3 ∧ (evenFaceSet I).card = 5) =
      {{0, 1, 4}, {0, 2, 5}, {0, 3, 6}, {1, 2, 4}, {1, 3, 5},
        {1, 4, 6}, {2, 3, 4}, {2, 4, 5}, {2, 5, 6}} := by
  decide +kernel

/-- Expand the outer square of the double second square on a six-simplex. -/
theorem outer_two {m : SimplexCategory} (a : (⦋4⦌ ⟶ m) → ZMod 2) (β : ⦋6⦌ ⟶ m) :
    steenrodSqFun 2 4 a β =
      a (faceOfFinset {0, 1, 2, 3, 4} (by decide) ≫ β) *
        a (faceOfFinset {0, 1, 4, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 2, 3, 4, 5} (by decide) ≫ β) *
        a (faceOfFinset {0, 1, 2, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 3, 4, 5, 6} (by decide) ≫ β) *
        a (faceOfFinset {0, 1, 2, 3, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 2, 3, 4} (by decide) ≫ β) *
        a (faceOfFinset {1, 2, 4, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 3, 4, 5} (by decide) ≫ β) *
        a (faceOfFinset {1, 2, 3, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 4, 5, 6} (by decide) ≫ β) *
        a (faceOfFinset {1, 2, 3, 4, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 2, 3, 4} (by decide) ≫ β) *
        a (faceOfFinset {2, 3, 4, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 2, 4, 5} (by decide) ≫ β) *
        a (faceOfFinset {2, 3, 4, 5, 6} (by decide) ≫ β) +
      a (faceOfFinset {0, 1, 2, 5, 6} (by decide) ≫ β) *
        a (faceOfFinset {2, 3, 4, 5, 6} (by decide) ≫ β) := by
  unfold steenrodSqFun
  rw [dite_eq_left (by decide)]
  unfold cupKFun
  rw [← Finset.sum_subset (Finset.filter_subset
    (fun I : Finset (Fin 7) ↦ I.card = 3 ∧ (evenFaceSet I).card = 5) Finset.univ)]
  · rw [cuts]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, dite_eq_left, add_assoc]
    rfl
  · intro I hI h
    exact dite_eq_right (fun hi ↦ h (Finset.mem_filter.mpr ⟨hI, hi⟩))

end HigherToposTheory.WielandTower
