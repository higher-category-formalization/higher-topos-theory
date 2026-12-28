module

public import HigherToposTheory.Chapter7.WielandSixTerms

/-!
# The outer faces of the nested differential
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {n j : ℕ} {m : SimplexCategory}

private theorem raise_d {a b c s t : ℕ} (x y : ZMod 2) (e : b = c)
    (h : b+(s+t) = n) (u : (B m).X a) :
    tensorRaise (innerFamily s x m) (innerFamily t y m) h ((B m).d a b u) =
      tensorRaise (innerFamily s x m) (innerFamily t y m)
        (show c+(s+t) = n by omega) ((B m).d a c u) := by
  subst c
  rfl

private theorem raise_faces (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2)
    (β : ⦋j+1⦌ ⟶ m) {d : ℕ} (e : j+k = d) :
    inFaces k s t h z x y β =
      tensorRaise (innerFamily s x m) (innerFamily t y m)
        (show d+(s+t) = n+(j+1) by omega) (((B m).XIsoOfEq e).hom
          (∑ i : Fin (j+2), innerCut k z (SimplexCategory.δ i ≫ β))) := by
  subst d
  have transport {a b : ℕ} (p : a = b) (q : j+k+(s+t) = a) (u : (B m).X (j+k)) :
      ((T m).XIsoOfEq p).hom
        (tensorRaise (innerFamily s x m) (innerFamily t y m) q u) =
      tensorRaise (innerFamily s x m) (innerFamily t y m) (q.trans p) u := by
    subst b
    rfl
  unfold inFaces
  simp_rw [← tensorRaise_innerCut k s t h]
  rw [← map_sum, transport]
  rfl

theorem outer_eq (k s t : ℕ) (h : k+(s+t)=n+1) (z x y : ZMod 2) (β : ⦋j+1⦌ ⟶ m) :
    midFace k s t h z x y β + inFaces k s t h z x y β = outerPair k s t h z x y β := by
  unfold midFace outerPair
  cases k with
  | zero =>
    rw [dite_eq_left rfl, raise_faces 0 s t h z x y β rfl, inner_d_zero]
    exact ZModModule.add_self _
  | succ k =>
    rw [dite_eq_right (Nat.succ_ne_zero k), raise_d x y (show j+(k+1) = j+1+k by omega),
      raise_faces (k+1) s t h z x y β (show j+(k+1) = j+1+k by omega),
      ← map_add, inner_d_succ, map_add]
    have hk : k+(s+t) = n := by omega
    rw [tensorRaise_innerCut k s t hk, tensorRaise_innerCut k s t hk]
    rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) z with rfl | rfl
    · rfl
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]
      exact add_comm _ _

end

end HigherToposTheory.WielandTower.FourOp.Specialize
