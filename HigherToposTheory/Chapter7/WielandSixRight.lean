module

public import HigherToposTheory.Chapter7.WielandSixTerms

/-!
# The two right faces of a nested cut
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

public theorem right_eq {n j : ℕ} {m : SimplexCategory} (k s t : ℕ) (h : k+(s+t)=n+1)
    (z x y : ZMod 2) (β : ⦋j+1⦌ ⟶ m) :
    rightFace k s t h z x β = rightPair k s t h z x y β := by
  unfold rightFace rightPair
  cases t with
  | zero =>
    have hz : tensorLowerRight (innerFamily s x m) (binaryFaces 0 m)
        (show j+1+k+(s+0)=n+(j+1)+1 by omega) = 0 := by
      apply pairExt (X := K.obj m) (Y := K.obj m)
      intro p q b u v
      change tensorLowerRight _ _ _ (joinCut (X := K.obj m) b u v) = 0
      rw [tensorLowerRight_joinCut]
      split
      · change joinCut (X := B m) (p := p+s) (q := q+0-1) _ _ 0 = 0
        simp [joinCut]
      · rfl
    rw [hz, dite_eq_left rfl]
    rfl
  | succ t =>
    let A := fun w => tensorRaise (innerFamily s x m) (innerFamily t w m)
      (show j+1+k+(s+t)=n+(j+1) by omega)
    have ha : tensorLowerRight (innerFamily s x m) (binaryFaces (t+1) m)
        (show j+1+k+(s+(t+1))=n+(j+1)+1 by omega) = A y + A (y+1) := by
      apply pairExt (X := K.obj m) (Y := K.obj m)
      intro p q b u v
      let a := joinCut (X := K.obj m) b u v
      change tensorLowerRight _ _ _ a = A y a + A (y+1) a
      unfold a A
      rw [tensorLowerRight_joinCut, dite_eq_left (by omega), tensorRaise_joinCut, tensorRaise_joinCut]
      change joinCut (X := B m) (p := p+s) (q := q+t) _ _
        (innerFamily t 0 m q v + innerFamily t 1 m q v) = _
      unfold joinCut
      rw [TensorProduct.tmul_add, map_add]
      -- Starting at 1 reverses the order of the two orientations.
      rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) y with rfl | rfl
      · rfl
      · exact add_comm _ _
    rw [ha, dite_eq_right (Nat.succ_ne_zero t)]
    change A y (innerCut k z β) + A (y+1) (innerCut k z β) = _
    exact congrArg₂ (· + ·) (tensorRaise_innerCut k s t (by omega) z x y β)
      (tensorRaise_innerCut k s t (by omega) z x (y+1) β)

end HigherToposTheory.WielandTower.FourOp.Specialize
