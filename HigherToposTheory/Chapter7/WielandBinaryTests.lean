module

import all HigherToposTheory.Chapter7.WielandSwapBase
public import HigherToposTheory.Chapter7.WielandFourCutBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Testing the two orientations of a binary cut
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis SimplicialSteenrod SimplicialEilenbergMacLane
noncomputable section
variable {m : SimplexCategory} {p q N s d e : ℕ}

abbrev B (m : SimplexCategory) := K.obj m ⊗ K.obj m
abbrev Form (m : SimplexCategory) (p : ℕ) := (K.obj m).X p ⟶ R
def readLeaf (u : Form m p) (l : ⦋p⦌ ⟶ m) : ZMod 2 := u (leaf l)
structure Tests (w : (B m).X d ⟶ R) (u : Form m p) (v : Form m q) : Prop where
  hit (h : p+q=d) (a : (K.obj m).X p) (b : (K.obj m).X q) :
    w (joinCut (X := K.obj m) h a b) = u a * v b
  miss {i j : ℕ} (h : i+j=d) (hi : i ≠ p) (a : (K.obj m).X i) (b : (K.obj m).X j) :
    w (joinCut (X := K.obj m) h a b) = 0

theorem readZero {w : (B m).X (N+s) ⟶ R} {u : Form m p} {v : Form m q}
    (hw : Tests w u v) (h : p+q=N+s) (β : ⦋N⦌ ⟶ m) :
    w (innerCut s 0 β) = cupKFun h (readLeaf u) (readLeaf v) β := by
  unfold innerCut allCuts
  simp only [ite_true, map_sum]
  by_cases hp : p ≤ N ∧ q ≤ N
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (by omega))]
    · rw [Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (by omega))]
      · rw [dite_eq_left h, ← scalar]
        unfold cut
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro I _
        split
        · exact hw.hit h _ _
        · exact map_zero _
      · intro j _ hj
        rw [dite_eq_right (by omega), map_zero]
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      split
      · unfold cut
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro I _
        split
        · exact hw.miss _ hi _ _
        · exact map_zero _
      · exact map_zero _
  · have z : cupKFun h (readLeaf u) (readLeaf v) β = 0 := by
      apply Finset.sum_eq_zero
      intro I _
      split
      · next ht =>
          have ho := card_oddFaceSet_of_card_evenFaceSet h ht.1 ht.2
          have a := Finset.card_le_univ (evenFaceSet I)
          have b := Finset.card_le_univ (oddFaceSet I)
          rw [Fintype.card_fin] at a b
          omega
      · rfl
    rw [z]
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_range] at hi hj
    split
    · unfold cut
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro I _
      split
      · exact hw.miss _ (by omega) _ _
      · exact map_zero _
    · exact map_zero _

theorem flipInner (β : ⦋N⦌ ⟶ m) :
    (Swap.braid (K.obj m) (K.obj m)).f (N+s) (innerCut s 0 β) = innerCut s 1 β := by
  unfold innerCut allCuts cut joinCut
  simp only [ite_true, one_ne_zero, ite_false, map_sum, apply_dite, map_zero, Swap.braid_tmul]

theorem readOne {w : (B m).X (N+s) ⟶ R} {u : Form m p} {v : Form m q}
    (hw : Tests w u v) (h : p+q=N+s) (β : ⦋N⦌ ⟶ m) :
    w (innerCut s 1 β) = cupKFun (N := N) (k := s) (by omega) (readLeaf v) (readLeaf u) β := by
  rw [← flipInner]
  apply readZero (w := (Swap.braid _ _).f _ ≫ w)
  constructor
  · intro a b c
    change w ((Swap.braid _ _).f _ _) = _
    unfold joinCut
    rw [Swap.braid_tmul, mul_comm]
    exact hw.hit _ _ _
  · intro i j a hi b c
    change w ((Swap.braid _ _).f _ _) = _
    unfold joinCut
    rw [Swap.braid_tmul]
    exact hw.miss _ (by omega) _ _

end

end HigherToposTheory.WielandTower.FourOp.Specialize
