module

public import HigherToposTheory.Chapter7.WielandSixTerms

/-!
# The left pair of faces of the nested cut
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

theorem left_eq {n j : ℕ} {m : SimplexCategory} (k s t : ℕ) (h : k+(s+t)=n+1)
    (z x y : ZMod 2) (β : ⦋j+1⦌ ⟶ m) :
    leftFace k s t h z y β = leftPair k s t h z x y β := by
  unfold leftFace
  have addApply {U V : Swap.V} (a b : U ⟶ V) (u : U) : (a+b) u = a u + b u := rfl
  cases s with
  | zero =>
    have e : tensorLowerLeft (innerFamily t y m) (binaryFaces 0 m)
        (show j+1+k+(0+t)=n+(j+1)+1 by omega) = 0 := by
      apply pairExt (X := K.obj m) (Y := K.obj m)
      intro p q b u v
      change tensorLowerLeft _ _ _ (joinCut (X := K.obj m) b u v) = 0
      rw [tensorLowerLeft_joinCut]
      split
      · exact join_zero_left _ _
      · rfl
    rw [e]
    rfl
  | succ s =>
    have hs : k+(s+t)=n := by omega
    have a : j+1+k+(s+t)=n+(j+1) := by omega
    have e : tensorLowerLeft (innerFamily t y m) (binaryFaces (s+1) m)
        (show j+1+k+(s+1+t)=n+(j+1)+1 by omega) =
        tensorRaise (innerFamily s x m) (innerFamily t y m) a +
        tensorRaise (innerFamily s (x+1) m) (innerFamily t y m) a := by
      apply pairExt (X := K.obj m) (Y := K.obj m)
      intro p q b u v
      rw [addApply]
      change tensorLowerLeft _ _ _ (joinCut (X := K.obj m) b u v) =
        tensorRaise _ _ _ (joinCut (X := K.obj m) b u v) +
        tensorRaise _ _ _ (joinCut (X := K.obj m) b u v)
      rw [tensorLowerLeft_joinCut, dite_eq_left (by omega), tensorRaise_joinCut, tensorRaise_joinCut]
      have bits : innerFamily s 0 m p + innerFamily s 1 m p =
          innerFamily s x m p + innerFamily s (x+1) m p := by
        rcases (show ∀ w : ZMod 2, w = 0 ∨ w = 1 by decide) x with rfl | rfl
        · rw [zero_add]
        · rw [show (1:ZMod 2)+1=0 by decide]
          exact add_comm _ _
      change joinCut (X := B m) (p := p+s) (q := q+t) (by omega)
        ((innerFamily s 0 m p + innerFamily s 1 m p) u) (innerFamily t y m q v) = _
      rw [bits, addApply]
      simp only [joinCut, TensorProduct.add_tmul, map_add]
    rw [e, addApply, tensorRaise_innerCut k s t hs, tensorRaise_innerCut k s t hs]
    rfl

end HigherToposTheory.WielandTower.FourOp.Specialize
