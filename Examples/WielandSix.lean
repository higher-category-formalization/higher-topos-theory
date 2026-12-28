module

import HigherToposTheory.Chapter7.WielandSixTransfer

/-!
# Concrete values of the weighted nested cuts
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum
noncomputable section
open SimplicialSteenrod ShuffleWeight
private theorem cutPoint {A : Type} [AddCommMonoid A]
    (f : (⦋0⦌ ⟶ ⦋0⦌) → (⦋0⦌ ⟶ ⦋0⦌) → A) :
    cut (p := 0) (q := 0) (k := 0) rfl (𝟙 ⦋0⦌) f = f (𝟙 _) (𝟙 _) := by
  unfold cut
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [dite_eq_left (by decide)]
    congr 1 <;> apply Subsingleton.elim
  · intro I _ h
    rw [dite_eq_right]
    exact fun e => h (Finset.eq_univ_of_card I (by simpa using e.1))
private theorem bit (x y : ZMod 2) :
    coeff 0 0 0 0 rfl x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  rw [coeff, ← scalar, cutPoint]
  revert x y
  decide
private theorem edge (n : ℕ) :
    prescribed fourNested n 0 = fourNested n n 0 0 (by omega) 0 0 0 := by
  unfold prescribed
  rw [dite_eq_left (Nat.zero_le n), Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · have bits : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp [bits, bit]
  · intro i _ hi
    simp [Ne.symm hi]

-- The vertical edge has just the outer degree-one cut.
example : evalOne 1 (prescribed fourNested 1 0) ⦋1⦌ 1 (leaf (𝟙 ⦋1⦌)) =
    fourCut 1 0 0 rfl 0 0 0 (𝟙 ⦋1⦌) := by
  rw [edge, fourNested, evalCut, fourFamily_leaf]

end
end HigherToposTheory.WielandTower.FourOp.Specialize
