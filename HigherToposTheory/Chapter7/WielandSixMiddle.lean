module

public import HigherToposTheory.Chapter7.WielandSixTerms

/-!
# The two inner differentials on the outer cut
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

theorem middle_eq {n j : ℕ} {m : SimplexCategory}
    (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) (β : ⦋j+1⦌ ⟶ m) :
    outFace k s t h z x y β + midFace k s t h z x y β =
      leftFace k s t h z y β + rightFace k s t h z x β := by
  unfold outFace midFace leftFace rightFace
  rw [← tensorRaise_innerCut]
  have e := innerTensor_leibniz (s := s) (t := t) m x y
    (show j+1+k+(s+t)=n+(j+1)+1 by omega)
  rw [dite_eq_left (by omega : 0 < j+1+k)] at e
  -- Align the two intermediate degrees before evaluating at the outer cut.
  have align (a b : ℕ) (ha : a = n+(j+1)+1) (hb : b = j+1+k-1) :
      tensorRaise (innerFamily s x m) (innerFamily t y m)
          (show j+1+k+(s+t) = a by omega) ≫ (T m).d a (n+(j+1)) +
        (B m).d (j+1+k) b ≫ tensorRaise (innerFamily s x m) (innerFamily t y m)
          (show b+(s+t) = n+(j+1) by omega) =
      tensorLowerLeft (innerFamily t y m) (binaryFaces s m)
          (show j+1+k+(s+t) = n+(j+1)+1 by omega) +
        tensorLowerRight (innerFamily s x m) (binaryFaces t m)
          (show j+1+k+(s+t) = n+(j+1)+1 by omega) := by
    subst a b
    exact e
  exact congrArg (fun f => f (innerCut k z β))
    (align (n+1+(j+1)) (j+k) (by omega) (by omega))

end HigherToposTheory.WielandTower.FourOp.Specialize
