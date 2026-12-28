module

public import HigherToposTheory.Chapter7.WielandSixBase

/-!
# Contributions to the nested differential on a positive-dimensional simplex
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {n j : ℕ} {m : SimplexCategory}

variable (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) (β : ⦋j+1⦌ ⟶ m)

def inFaces : (T m).X (n+(j+1)) :=
  ((T m).XIsoOfEq (show n+1+j=n+(j+1) by omega)).hom
    (∑ i : Fin (j+2), fourCut k s t h z x y (SimplexCategory.δ i ≫ β))

def outFace : (T m).X (n+(j+1)) :=
  (T m).d (n+1+(j+1)) (n+(j+1)) (fourCut k s t h z x y β)

def midFace : (T m).X (n+(j+1)) :=
  tensorRaise (innerFamily s x m) (innerFamily t y m)
    (show j+k+(s+t) = n+(j+1) by omega)
    ((B m).d (j+1+k) (j+k) (innerCut k z β))

def leftFace : (T m).X (n+(j+1)) :=
  tensorLowerLeft (innerFamily t y m) (binaryFaces s m)
    (show j+1+k+(s+t)=n+(j+1)+1 by omega) (innerCut k z β)

def rightFace : (T m).X (n+(j+1)) :=
  tensorLowerRight (innerFamily s x m) (binaryFaces t m)
    (show j+1+k+(s+t)=n+(j+1)+1 by omega) (innerCut k z β)

def outerPair : (T m).X (n+(j+1)) :=
  if hz : k = 0 then 0 else
    fourCut (n := n) (k-1) s t (by omega) z x y β +
    fourCut (n := n) (k-1) s t (by omega) (z+1) x y β

def leftPair : (T m).X (n+(j+1)) :=
  if hz : s = 0 then 0 else
    fourCut (n := n) k (s-1) t (by omega) z x y β +
    fourCut (n := n) k (s-1) t (by omega) z (x+1) y β

def rightPair : (T m).X (n+(j+1)) :=
  if hz : t = 0 then 0 else
    fourCut (n := n) k s (t-1) (by omega) z x y β +
    fourCut (n := n) k s (t-1) (by omega) z x (y+1) β

end

end HigherToposTheory.WielandTower.FourOp.Specialize
