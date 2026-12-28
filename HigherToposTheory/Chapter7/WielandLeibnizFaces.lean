module
public import HigherToposTheory.Chapter7.WielandLeibnizRule
public import HigherToposTheory.Chapter7.WielandComposeBinary
import all HigherToposTheory.Chapter7.WielandComposeBinary

/-!
# The two orientations in the boundary of a binary cut
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

public theorem innerFamily_boundary_pos (s : ℕ) (x : ZMod 2) (m : SimplexCategory)
    (i a : ℕ) (h : i+(s+1)=a+1) :
    raiseBoundary (X := K.obj m) (Y := B m) (s := s+1) (innerFamily (s+1) x m) i a h =
      (innerFamily s 0 m i + innerFamily s 1 m i) ≫
        ((B m).XIsoOfEq (show i+s=a by omega)).hom := by
  obtain rfl : a = i+s := by omega
  cases i with
  | zero =>
    simp only [raiseBoundary, lt_irrefl, ↓reduceDIte, add_zero]
    exact innerFamily_d_vertex s x m
  | succ N =>
    simp only [raiseBoundary, Nat.succ_pos, ↓reduceDIte]
    exact innerFamily_d_succ s x m N

public theorem innerFamily_boundary_zero (x : ZMod 2) (m : SimplexCategory)
    (i a : ℕ) (h : i+0=a+1) :
    raiseBoundary (X := K.obj m) (Y := B m) (s := 0) (innerFamily 0 x m) i a h = 0 := by
  obtain rfl : i = a+1 := by omega
  simp only [raiseBoundary, Nat.succ_pos, ↓reduceDIte]
  apply leaf_ext
  intro β
  change ((innerFamily 0 x m (a+1) ≫ (B m).d (a+1+0) (a+0)) +
    ((K.obj m).d (a+1) a ≫ innerFamily 0 x m a)) (leaf β) = 0
  rw [plus_apply, innerFamily_d_zero x m a]
  simpa only [ZModModule.neg_eq_self] using
    neg_add_cancel (((K.obj m).d (a+1) a ≫ innerFamily 0 x m a) (leaf β))

end HigherToposTheory.WielandTower.FourOp.Specialize
