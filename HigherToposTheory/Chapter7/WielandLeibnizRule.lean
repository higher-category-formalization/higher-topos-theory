module
public import HigherToposTheory.Chapter7.WielandPermutationExt
public import HigherToposTheory.Chapter7.WielandBinaryDifferential
import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutJoin

/-!
# The tensor product rule for homogeneous maps over the field with two elements
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis Swap
@[expose] public section
noncomputable section
variable {X Y : Target} {s t i j n d : ℕ}

/-- Boundary of a homogeneous map, including the vertex convention. -/
def raiseBoundary (f : ∀ i, X.X i ⟶ Y.X (i+s)) (i a : ℕ) (h : i+s=a+1) :
    X.X i ⟶ Y.X a :=
  f i ≫ Y.d (i+s) a +
    if hi : 0 < i then X.d i (i-1) ≫ f (i-1) ≫
      (Y.XIsoOfEq (show i-1+s=a by omega)).hom else 0

private theorem addApply {U V : Swap.V} (a b : U ⟶ V) (x : U) : (a+b) x = a x + b x := rfl
private theorem zeroApply {U V : Swap.V} (x : U) : (0 : U ⟶ V) x = 0 := rfl

variable (f : ∀ i, X.X i ⟶ Y.X (i+s)) (g : ∀ j, X.X j ⟶ Y.X (j+t))
variable (A : ∀ n e, n+(s+t)=e → ((X ⊗ X).X n ⟶ (Y ⊗ Y).X e))
variable (pureA : ∀ n e (h : n+(s+t)=e) i j (b : i+j=n) (x : X.X i) (y : X.X j),
    A n e h (joinCut (X := X) b x y) =
      joinCut (X := Y) (p := i+s) (q := j+t) (by omega) (f i x) (g j y))
variable (L R : (X ⊗ X).X n ⟶ (Y ⊗ Y).X d)

private theorem joinD₁ (e : i+j=n) (r : n=d+1) (x : X.X i) (y : X.X j) :
    mapBifunctor.D₁ X X F c n d (joinCut (X := X) e x y) =
      if hz : 0 < i then joinCut (X := X) (p := i-1) (q := j) (by omega)
        (X.d i (i-1) x) y else 0 := by
  have eq := mapBifunctor.ι_D₁ X X F c n d i j e
  cases i with
  | zero =>
    rw [mapBifunctor.d₁_eq_zero _ _ _ _ _ _ _ (by simp)] at eq
    rw [dite_eq_right (by omega)]
    exact ConcreteCategory.congr_hom eq (x ⊗ₜ[ZMod 2] y)
  | succ i =>
    rw [mapBifunctor.d₁_eq _ _ _ _ (show c.Rel (i+1) i from rfl) _ _ (show i+j=d by omega), Swap.signs] at eq
    rw [dite_eq_left (by omega)]
    exact ConcreteCategory.congr_hom eq (x ⊗ₜ[ZMod 2] y)

private theorem castJoin₁ {a b : ℕ} (e : a=b) (r : b+j=d)
    (x : X.X a) (y : X.X j) :
    joinCut (X := X) (p := b) (q := j) r ((X.XIsoOfEq e).hom x) y =
    joinCut (X := X) (p := a) (q := j) (by omega) x y := by
  subst b
  rfl

include pureA in
private theorem side₁ (h : n+(s+t)=d+1) (b : i+j=n) (x : X.X i) (y : X.X j) :
    mapBifunctor.D₁ Y Y F c (d+1) d (A n (d+1) h (joinCut (X := X) b x y)) +
      (if hn : 0 < n then A (n-1) d (by omega)
        (mapBifunctor.D₁ X X F c n (n-1) (joinCut (X := X) b x y)) else 0) =
        if hi : 0 < i+s then joinCut (X := Y) (p := i+s-1) (q := j+t) (by omega)
          (raiseBoundary f i _ (by omega) x) (g j y) else 0 := by
  rw [pureA, joinD₁ (show i+s+(j+t)=d+1 by omega) rfl]
  by_cases hz : 0 < i
  · rw [dite_eq_left (show 0 < i+s by omega), dite_eq_left (show 0 < n by omega),
      joinD₁ b (show n=n-1+1 by omega), dite_eq_left hz, pureA, dite_eq_left (show 0 < i+s by omega)]
    simp only [raiseBoundary, dite_eq_left hz, addApply, ModuleCat.comp_apply]
    unfold joinCut
    rw [TensorProduct.add_tmul, map_add]
    exact congrArg (_ + ·) (castJoin₁ (X := Y) (a := i-1+s) (b := i+s-1)
      (by omega) (by omega) (f (i-1) (X.d i (i-1) x)) (g j y)).symm
  · have aux : (if hn : 0 < n then A (n-1) d (by omega)
        (mapBifunctor.D₁ X X F c n (n-1) (joinCut (X := X) b x y)) else 0) = 0 := by
      split
      · rw [joinD₁ b (show n=n-1+1 by omega), dite_eq_right hz, map_zero]
      · rfl
    rw [aux, add_zero]
    simp only [raiseBoundary, dite_eq_right hz, add_zero, ModuleCat.comp_apply]

private theorem joinD₂ (e : i+j=n) (r : n=d+1) (x : X.X i) (y : X.X j) :
    mapBifunctor.D₂ X X F c n d (joinCut (X := X) e x y) =
      if hz : 0 < j then joinCut (X := X) (p := i) (q := j-1) (by omega)
        x (X.d j (j-1) y) else 0 := by
  have eq := mapBifunctor.ι_D₂ X X F c n d i j e
  cases j with
  | zero =>
    rw [mapBifunctor.d₂_eq_zero _ _ _ _ _ _ _ (by simp)] at eq
    rw [dite_eq_right (by omega)]
    exact ConcreteCategory.congr_hom eq (x ⊗ₜ[ZMod 2] y)
  | succ j =>
    rw [mapBifunctor.d₂_eq _ _ _ _ _ (show c.Rel (j+1) j from rfl) _ (show i+j=d by omega), Swap.signs] at eq
    rw [dite_eq_left (by omega)]
    exact ConcreteCategory.congr_hom eq (x ⊗ₜ[ZMod 2] y)

private theorem castJoin₂ {a b : ℕ} (e : a=b) (r : i+b=d)
    (x : X.X i) (y : X.X a) :
    joinCut (X := X) (p := i) (q := b) r x ((X.XIsoOfEq e).hom y) =
    joinCut (X := X) (p := i) (q := a) (by omega) x y := by
  subst b
  rfl

include pureA in
private theorem side₂ (h : n+(s+t)=d+1) (b : i+j=n) (x : X.X i) (y : X.X j) :
    mapBifunctor.D₂ Y Y F c (d+1) d (A n (d+1) h (joinCut (X := X) b x y)) +
      (if hn : 0 < n then A (n-1) d (by omega)
        (mapBifunctor.D₂ X X F c n (n-1) (joinCut (X := X) b x y)) else 0) =
        if hj : 0 < j+t then joinCut (X := Y) (p := i+s) (q := j+t-1) (by omega)
          (f i x) (raiseBoundary g j _ (by omega) y) else 0 := by
  rw [pureA, joinD₂ (show i+s+(j+t)=d+1 by omega) rfl]
  by_cases hz : 0 < j
  · rw [dite_eq_left (show 0 < j+t by omega), dite_eq_left (show 0 < n by omega),
      joinD₂ b (show n=n-1+1 by omega), dite_eq_left hz, pureA, dite_eq_left (show 0 < j+t by omega)]
    simp only [raiseBoundary, dite_eq_left hz, addApply, ModuleCat.comp_apply]
    unfold joinCut
    rw [TensorProduct.tmul_add, map_add]
    exact congrArg (_ + ·) (castJoin₂ (X := Y) (a := j-1+t) (b := j+t-1)
      (by omega) (by omega) (f i x) (g (j-1) (X.d j (j-1) y))).symm
  · have aux : (if hn : 0 < n then A (n-1) d (by omega)
        (mapBifunctor.D₂ X X F c n (n-1) (joinCut (X := X) b x y)) else 0) = 0 := by
      split
      · rw [joinD₂ b (show n=n-1+1 by omega), dite_eq_right hz, map_zero]
      · rfl
    rw [aux, add_zero]
    simp only [raiseBoundary, dite_eq_right hz, add_zero, ModuleCat.comp_apply]
variable (h : n+(s+t)=d+1)
include pureA in
theorem tensorLeibniz
    (hl : ∀ i j (b : i+j=n) (x : X.X i) (y : X.X j),
      L (joinCut (X := X) b x y) =
        if hi : 0 < i+s then joinCut (X := Y) (p := i+s-1) (q := j+t) (by omega)
          (raiseBoundary f i _ (by omega) x) (g j y) else 0)
    (hr : ∀ i j (b : i+j=n) (x : X.X i) (y : X.X j),
      R (joinCut (X := X) b x y) =
        if hj : 0 < j+t then joinCut (X := Y) (p := i+s) (q := j+t-1) (by omega)
          (f i x) (raiseBoundary g j _ (by omega) y) else 0) :
    A n (d+1) h ≫ (Y ⊗ Y).d (d+1) d +
      (if hn : 0 < n then (X ⊗ X).d n (n-1) ≫ A (n-1) d (by omega) else 0) =
    L + R := by
  apply pairExt (X := X) (Y := X)
  intro i j b x y
  have hy : (Y ⊗ Y).d (d+1) d = _ := mapBifunctor.d_eq Y Y F c (d+1) d
  have hx : (X ⊗ X).d n (n-1) = _ := mapBifunctor.d_eq X X F c n (n-1)
  change (A n (d+1) h ≫ (Y ⊗ Y).d (d+1) d + (if hn : 0 < n then (X ⊗ X).d n (n-1) ≫ A (n-1) d (by omega) else 0)) (joinCut (X := X) b x y) = (L + R) (joinCut (X := X) b x y)
  rw [hy, hx, addApply, addApply, hl, hr,
    ← side₁ f g A pureA h b x y, ← side₂ f g A pureA h b x y]
  by_cases hn : 0 < n <;>
    simp only [hn, ↓reduceDIte, ModuleCat.comp_apply, addApply,
      map_add, zeroApply, add_zero]
  exact add_add_add_comm _ _ _ _
end
end
end HigherToposTheory.WielandTower.FourOp.Specialize
