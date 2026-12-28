module

public import HigherToposTheory.Chapter7.WielandBinaryDetect
import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Binary cup differentials in both orientations
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod SimplicialEilenbergMacLane
noncomputable section
variable {m : SimplexCategory} {p q N s d e : ℕ}
open Swap

theorem flipBack (β : ⦋N⦌ ⟶ m) :
    (braid (K.obj m) (K.obj m)).f (N+s) (innerCut s 1 β) = innerCut s 0 β := by
  rw [← flipInner]
  have h := congrArg (fun f : B m ⟶ B m => f.f (N+s)) (Swap.square (K.obj m) (K.obj m))
  exact ConcreteCategory.congr_hom h (innerCut s 0 β)

theorem flipD (a : (B m).X e) :
    (braid (K.obj m) (K.obj m)).f d ((B m).d e d a) =
      (B m).d e d ((braid (K.obj m) (K.obj m)).f e a) :=
  ConcreteCategory.congr_hom ((braid (K.obj m) (K.obj m)).comm e d).symm a

theorem flipCast (h : e=d) (a : (B m).X e) :
    (braid (K.obj m) (K.obj m)).f d (((B m).XIsoOfEq h).hom a) =
      ((B m).XIsoOfEq h).hom ((braid (K.obj m) (K.obj m)).f e a) := by
  subst h
  rfl

theorem inner_d_succ (s : ℕ) (x : ZMod 2) (β : ⦋N+1⦌ ⟶ m) :
    (B m).d (N+1+(s+1)) (N+1+s) (innerCut (s+1) x β) +
      ((B m).XIsoOfEq (show N+(s+1)=N+1+s by omega)).hom
        (∑ i : Fin (N+2), innerCut (s+1) x (SimplexCategory.δ i ≫ β)) =
      innerCut s 0 β + innerCut s 1 β := by
  have dup (a b : (B m).X (N+1+s)) : a + (a + b) = b := by
    have z : a + a = 0 := by simpa only [ZModModule.neg_eq_self] using neg_add_cancel a
    rw [← add_assoc a a b, z, zero_add]
  have aux := innerPositive β s
  rw [add_assoc _ (innerCut s 0 β) _] at aux
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · rw [aux, dup]
  · have h := congrArg (fun a => (braid (K.obj m) (K.obj m)).f (N+1+s) a) aux
    simp only [map_add, flipD, flipCast, map_sum, flipInner, flipBack] at h
    rw [map_sum, h, dup, add_comm (innerCut s 1 β)]

theorem inner_d_zero (x : ZMod 2) (β : ⦋N+1⦌ ⟶ m) :
    (B m).d (N+1+0) (N+0) (innerCut 0 x β) =
      ∑ i : Fin (N+2), innerCut 0 x (SimplexCategory.δ i ≫ β) := by
  have hx : x = 0 ∨ x = 1 := by revert x; decide
  rcases hx with rfl | rfl
  · exact (innerBase β).symm
  · have h := congrArg (fun a => (braid (K.obj m) (K.obj m)).f (N+0) a) (innerBase β).symm
    simp only [flipD, map_sum, flipInner] at h
    exact h

theorem vertexHigh (s : ℕ) (x : ZMod 2) (β : ⦋0⦌ ⟶ m) : innerCut (s+1) x β = 0 := by
  simp [innerCut, allCuts, Finset.range_one]

theorem vertexFlip (β : ⦋0⦌ ⟶ m) : innerCut 0 1 β = innerCut 0 0 β := by
  simp only [innerCut, allCuts, Nat.zero_add, eq_self, Finset.range_one, Finset.sum_singleton, dite_true,
    cut, one_ne_zero, ite_false, ite_true]
  apply Finset.sum_congr rfl
  intro I _
  split
  · have z : ∀ a : ⦋0⦌ ⟶ ⦋0⦌, a = 𝟙 _ := fun _ => Subsingleton.elim _ _
    simp only [z]
  · rfl

theorem inner_d_vertex (s : ℕ) (x : ZMod 2) (β : ⦋0⦌ ⟶ m) :
    (B m).d (0+(s+1)) (0+s) (innerCut (s+1) x β) = innerCut s 0 β + innerCut s 1 β := by
  rw [vertexHigh, map_zero]
  cases s with
  | zero =>
    rw [vertexFlip]
    simpa only [ZModModule.neg_eq_self] using (neg_add_cancel (innerCut 0 0 β)).symm
  | succ s => rw [vertexHigh, vertexHigh, add_zero]

end

end HigherToposTheory.WielandTower.FourOp.Specialize
