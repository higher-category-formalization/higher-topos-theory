module
import HigherToposTheory.Chapter7.WielandFourCutOuterZero

/-! Nested cuts on the point and on elementary degeneracies. -/

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod

private lemma cuts_point {A : Type} [AddCommMonoid A]
    (f : ∀ p q : ℕ, p + q = 0 + 0 → (⦋p⦌ ⟶ ⦋0⦌) → (⦋q⦌ ⟶ ⦋0⦌) → A) :
    allCuts 0 (𝟙 ⦋0⦌) f = f 0 0 rfl (𝟙 _) (𝟙 _) := by
  simp only [allCuts, Nat.zero_add, Finset.range_one, Finset.sum_singleton, ↓reduceDIte, cut]
  rw [Finset.sum_eq_single Finset.univ]
  · have h : (Finset.univ : Finset (Fin (0 + 1))).card = 0 + 1 ∧
        (evenFaceSet (N := 0) Finset.univ).card = 0 + 1 := by decide
    rw [dite_eq_left h]
    exact congrArg₂ (f 0 0 rfl) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  · intro I _ hI
    exact dite_eq_right fun h => hI
      (Finset.eq_of_subset_of_card_le (Finset.subset_univ I) (by simp [h.1]))
  · simp

example (z x y : ZMod 2) :
    fourCut 0 0 0 rfl z x y (𝟙 ⦋0⦌) =
      let v := leaf (𝟙 ⦋0⦌)
      let w := joinCut (X := K.obj ⦋0⦌) (p := 0) (q := 0) rfl v v
      joinCut (X := K.obj ⦋0⦌ ⊗ K.obj ⦋0⦌) (p := 0) (q := 0) rfl w w := by
  simp only [fourCut, cuts_point, innerCut, ite_self]

example {n d : ℕ} (k s t : ℕ) (hn : k + (s + t) = n) (z x y : ZMod 2)
    (i : Fin (d + 1)) :
    fourCut k s t hn z x y (SimplexCategory.σ i) = 0 := by
  apply four_zero
  intro h
  exact Nat.not_succ_le_self d (SimplexCategory.len_le_of_mono (SimplexCategory.σ i))

end HigherToposTheory.WielandTower.FourOp.Specialize
