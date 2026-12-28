module

public import HigherToposTheory.Chapter7.WielandLeibnizLower
public import HigherToposTheory.Chapter7.WielandLeibnizFaces
public import HigherToposTheory.Chapter7.WielandComposeTensor
import all HigherToposTheory.Chapter7.WielandLeibnizRule

@[expose] public section

/-!
# The tensor differential of the two inner cuts
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {X Y : Target} {s t n d : ℕ}

theorem tensorRaise_leibniz (f : ∀ i, X.X i ⟶ Y.X (i+s))
    (g : ∀ j, X.X j ⟶ Y.X (j+t)) (h : n+(s+t)=d+1) :
    tensorRaise f g h ≫ (Y ⊗ Y).d (d+1) d +
      (if hn : 0 < n then (X ⊗ X).d n (n-1) ≫
        tensorRaise f g (show n-1+(s+t)=d by omega) else 0) =
    tensorLowerLeft g (raiseBoundary f) h + tensorLowerRight f (raiseBoundary g) h :=
  tensorLeibniz f g (fun _ _ a => tensorRaise f g a)
    (fun _ _ a _ _ b x y => tensorRaise_joinCut f g a b x y)
    (h := h) (L := tensorLowerLeft g (raiseBoundary f) h)
    (R := tensorLowerRight f (raiseBoundary g) h)
    (hl := tensorLowerLeft_joinCut g (raiseBoundary f) h)
    (hr := tensorLowerRight_joinCut f (raiseBoundary g) h)

def binaryFaces (s : ℕ) (m : SimplexCategory) (i a : ℕ) (h : i+s=a+1) :
    (K.obj m).X i ⟶ (B m).X a :=
  match s with
  | 0 => 0
  | r+1 => (innerFamily r 0 m i + innerFamily r 1 m i) ≫
      ((B m).XIsoOfEq (show i+r=a by omega)).hom

theorem binaryFaces_eq (s : ℕ) (x : ZMod 2) (m : SimplexCategory) :
    raiseBoundary (innerFamily s x m) = binaryFaces s m := by
  funext i a h
  cases s with
  | zero => exact innerFamily_boundary_zero x m i a h
  | succ s => exact innerFamily_boundary_pos s x m i a h

theorem innerTensor_leibniz (m : SimplexCategory) (x y : ZMod 2) (h : n+(s+t)=d+1) :
    tensorRaise (innerFamily s x m) (innerFamily t y m) h ≫ (T m).d (d+1) d +
      (if hn : 0 < n then (B m).d n (n-1) ≫
        tensorRaise (innerFamily s x m) (innerFamily t y m)
          (show n-1+(s+t)=d by omega) else 0) =
    tensorLowerLeft (innerFamily t y m) (binaryFaces s m) h +
    tensorLowerRight (innerFamily s x m) (binaryFaces t m) h := by
  have e := tensorRaise_leibniz (innerFamily s x m) (innerFamily t y m) h
  rw [binaryFaces_eq, binaryFaces_eq] at e
  exact e

end
end HigherToposTheory.WielandTower.FourOp.Specialize
