module

public import HigherToposTheory.Chapter7.WielandFaceProfile
import HigherToposTheory.Chapter7.WielandProfileBoundary
import HigherToposTheory.Chapter7.WielandMatrixRealize
import HigherToposTheory.Chapter7.WielandProfileAdjacent
import HigherToposTheory.Chapter7.WielandProfileParity

/-!
# A uniform test for unary operations one degree above the generator

For HTT Warning 7.2.2.31, the boundary relation on tetrahedron tables
extends to every symmetric matrix with zero diagonal and even rows.
The row functions determine the original operations.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

variable {n : ℕ}

/-- The row sum of the profile evaluations vanishes on any such matrix. -/
theorem profile_matrix_sum (f : EM n ⟶ EM (n+1))
    (G : Fin (n+3) → Fin (n+3) → ZMod 2)
    (hsym : ∀ i j, G i j = G j i) (hd : ∀ i, G i i = 0) (he : ∀ i, ∑ j, G i j = 0) :
    ∑ i, profileEval f (deletedRow G i) = 0 := by
  obtain ⟨y, hy⟩ := matrix_realize G hsym hd he
  simpa only [hy] using profile_boundary f y

/-- A combinatorial bound on normalized row functions gives the corresponding
bound on cocycles, before quotienting by homotopy. -/
theorem profile_test_injective
    (v : Fin (n+2) → ZMod 2)
    (test : ∀ F : (Fin (n+2) → ZMod 2) → ZMod 2,
      (∀ w : Fin (n+2) → ZMod 2, ∑ i, w i ≠ 0 → F w = 0) →
      (∀ (i : Fin (n+1)) (a : ZMod 2), F (fun j => if j = i.castSucc ∨ j = i.succ then a else 0) = 0) →
      (∀ G : Fin (n+3) → Fin (n+3) → ZMod 2, (∀ i j, G i j = G j i) →
        (∀ i, G i i = 0) → (∀ i, ∑ j, G i j = 0) → ∑ i, F (deletedRow G i) = 0) →
      F v = 0 → ∀ w, F w = 0) :
    Function.Injective (fun f : EM n ⟶ EM (n+1) => profileEval f v) := by
  intro f g h
  have hz := test (fun w => profileEval f w - profileEval g w)
    (fun w hw => by rw [profileEval_odd f w hw, profileEval_odd g w hw, sub_self])
    (fun i a => by rw [profileEval_adjacent f i a, profileEval_adjacent g i a, sub_self])
    (fun G hs hd he => by
      rw [Finset.sum_sub_distrib, profile_matrix_sum f G hs hd he,
        profile_matrix_sum g G hs hd he, sub_self]) (sub_eq_zero.mpr h)
  exact profileEval_injective n (funext fun w => sub_eq_zero.mp (hz w))

end HigherToposTheory.WielandTower
