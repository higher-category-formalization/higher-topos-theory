module

import HigherToposTheory.Chapter7.WielandLeibnizTensor

/-!
# The differential on the interval with both inner shifts zero
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

example (x y z : ZMod 2) :
    let a := innerCut 0 z (𝟙 ⦋1⦌)
    let U := innerFamily 0 x ⦋1⦌
    let V := innerFamily 0 y ⦋1⦌
    (T ⦋1⦌).d 1 0 (tensorRaise U V (show 1+(0+0)=1 by rfl) a) =
      tensorRaise U V (show 0+(0+0)=0 by rfl) ((B ⦋1⦌).d 1 0 a) := by
  intro a U V
  have e := innerTensor_leibniz ⦋1⦌ x y (s := 0) (t := 0) (n := 1) (d := 0) rfl
  have el : tensorLowerLeft V (binaryFaces 0 ⦋1⦌) (show 1+(0+0)=0+1 by rfl) = 0 := by
    apply pairExt (X := K.obj ⦋1⦌) (Y := K.obj ⦋1⦌)
    intro i j b u v
    exact (tensorLowerLeft_joinCut V (binaryFaces 0 ⦋1⦌) _ i j b u v).trans
      (by split <;> simp [binaryFaces])
  have er : tensorLowerRight U (binaryFaces 0 ⦋1⦌) (show 1+(0+0)=0+1 by rfl) = 0 := by
    apply pairExt (X := K.obj ⦋1⦌) (Y := K.obj ⦋1⦌)
    intro i j b u v
    exact (tensorLowerRight_joinCut U (binaryFaces 0 ⦋1⦌) _ i j b u v).trans
      (by split <;> simp [binaryFaces])
  rw [el, er, add_zero (0 : (B ⦋1⦌).X 1 ⟶ (T ⦋1⦌).X 0), dite_eq_left (show 0 < 1 by decide)] at e
  have ee := eq_neg_of_add_eq_zero_left e
  rw [ZModModule.neg_eq_self] at ee
  exact ConcreteCategory.congr_hom ee a

end HigherToposTheory.WielandTower.FourOp.Specialize
