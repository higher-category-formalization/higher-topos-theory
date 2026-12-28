module

public import HigherToposTheory.Chapter7.WielandSixBase

/-!
# The six-face equation on vertices
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {n j : ℕ} {m : SimplexCategory}

theorem vertexCutHigh (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2)
    (β : ⦋0⦌ ⟶ m) : fourCut k s t h z x y β = 0 := by
  unfold fourCut allCuts
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
  split
  · unfold cut
    apply Finset.sum_eq_zero
    intro I _
    split
    · cases s <;> cases t
      · omega
      all_goals simp [vertexHigh, joinCut]
    · rfl
  · rfl

theorem vertexCutBits (z x y : ZMod 2) (β : ⦋0⦌ ⟶ m) :
    fourCut 0 0 0 rfl z x y β = fourCut 0 0 0 rfl 0 0 0 β := by
  have flip (u : ZMod 2) : innerCut 0 u β = innerCut 0 0 β := by
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) u with rfl|rfl
    · rfl
    · exact vertexFlip β
  have e : ∀ a : ⦋0⦌ ⟶ ⦋0⦌, a = 𝟙 _ := fun _ => Subsingleton.elim _ _
  simp only [fourCut, allCuts, Nat.zero_add, eq_self, Finset.range_one, Finset.sum_singleton, dite_true,
    cut, ite_true]
  apply Finset.sum_congr rfl
  intro I _
  split
  · simp only [e, Category.id_comp, flip, ite_self]
  · rfl

theorem sixVertex (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2)
    (β : ⦋0⦌ ⟶ m) :
    (T m).d (n+1+0) (n+0) (fourCut k s t h z x y β) = cutFaces k s t h z x y β := by
  have pair (a b c : ℕ) (e : a+(b+c)=n) (u v w u' v' w' : ZMod 2) :
      fourCut a b c e u v w β + fourCut a b c e u' v' w' β = 0 := by
    cases n with
    | succ n => rw [vertexCutHigh, vertexCutHigh, zero_add]
    | zero =>
      obtain ⟨rfl,rfl,rfl⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by omega
      rw [vertexCutBits u v w, vertexCutBits u' v' w']
      simpa only [ZModModule.neg_eq_self] using neg_add_cancel (fourCut 0 0 0 rfl 0 0 0 β)
  rw [vertexCutHigh, map_zero]
  simp only [cutFaces, six, pair, dite_eq_ite, ite_self, zero_add]

end

end HigherToposTheory.WielandTower.FourOp.Specialize
