module

public import HigherToposTheory.Chapter7.WielandComposeFamily
public import HigherToposTheory.Chapter7.WielandLeibnizTensor
public import HigherToposTheory.Chapter7.WielandToggleFamily

/-!
# The six faces of the nested operation
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {n j : ℕ} {m : SimplexCategory}

def six {M : Type} [AddCommGroup M]
    (v : ∀ k s t : ℕ, k+(s+t)=n → ZMod 2 → ZMod 2 → ZMod 2 → M)
    (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) : M :=
  (if hk : k = 0 then 0 else
    v (k-1) s t (by omega) z x y + v (k-1) s t (by omega) (z+1) x y) +
  ((if hs : s = 0 then 0 else
    v k (s-1) t (by omega) z x y + v k (s-1) t (by omega) z (x+1) y) +
   (if ht : t = 0 then 0 else
    v k s (t-1) (by omega) z x y + v k s (t-1) (by omega) z x (y+1)))

def cutFaces (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2)
    (β : ⦋j⦌ ⟶ m) : (T m).X (n+j) :=
  six (n := n) (fun a b c e u v w => fourCut a b c e u v w β) k s t h z x y

def SixSucc : Prop := ∀ (n k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2)
    (m : SimplexCategory) (j : ℕ) (β : ⦋j+1⦌ ⟶ m),
  (T m).d (n+1+(j+1)) (n+(j+1)) (fourCut k s t h z x y β) +
    ((T m).XIsoOfEq (show n+1+j=n+(j+1) by omega)).hom
      (∑ i : Fin (j+2), fourCut k s t h z x y (SimplexCategory.δ i ≫ β)) =
    cutFaces k s t h z x y β

end

end HigherToposTheory.WielandTower.FourOp.Specialize
