module

import HigherToposTheory.Chapter7.BrownGitlerDual
import HigherToposTheory.Chapter7.BrownGitlerExtension
import HigherToposTheory.Chapter7.WielandPolynomialTensor
import HigherToposTheory.Chapter7.WielandPolynomialSquares

/-!
# A nonzero square sequence in the positive polynomial tensor with J(n)

Classify the degree-n polynomial coefficient and evaluate it on the monomial
of degree n. With this fixed top class as coefficient, the positive squares
of orders 1, 2, 4, … successively double the polynomial exponent.
-/

noncomputable section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open BrownGitler

local notation "J" => representer
local notation "H" => positivePolynomialTensor

/-- The image of the monomial under the map classifying its coefficient. -/
def topCoefficient (n : ℕ) : (J n).grade n :=
  (classify n polynomialModule (LinearMap.id (R := ZMod 2) (M := ZMod 2))).map n (monomial n)

theorem evaluation_topCoefficient (n : ℕ) : BrownGitler.evaluation n (topCoefficient n) = 1 :=
  DFunLike.congr_fun (evaluation_classify n polynomialModule
    (LinearMap.id (R := ZMod 2) (M := ZMod 2))) (monomial n)

/-- The pure tensor with polynomial exponent d - n and top coefficient in J(n). -/
def control (n d : ℕ) (h : n < d) : (H (J n)).grade d :=
  ⟨tensorPure (J n).toSquareAction d ⟨n, by omega⟩ (topCoefficient n), by
    rw [mem_positiveTensorGrade, tensorPure, LinearMap.single_apply,
      Pi.single_eq_of_ne (by intro e; exact h.ne (congrArg Fin.val e).symm)]⟩

theorem control_ne_zero (n d : ℕ) (h : n < d) : control n d h ≠ 0 := by
  intro e
  have he := congrArg (fun x : (H (J n)).grade d => BrownGitler.evaluation n (x.val ⟨n, by omega⟩)) e
  change BrownGitler.evaluation n (tensorPure _ d ⟨n, by omega⟩ (topCoefficient n) ⟨n, by omega⟩) =
    BrownGitler.evaluation n 0 at he
  simp [tensorPure, evaluation_topCoefficient] at he

example (n : ℕ) : control n (n + 1) (Nat.lt_succ_self n) ≠ 0 :=
  control_ne_zero _ _ _

/-- The constant coordinate is the only one in grade zero. -/
theorem positive_grade_zero (M : UnstableModule) : Subsingleton ((H M).grade 0) := by
  constructor
  intro x y
  apply Subtype.ext
  funext i
  rw [show i = Fin.last 0 from Fin.ext (by simp)]
  exact ((mem_positiveTensorGrade _ _ _).mp x.property).trans
    ((mem_positiveTensorGrade _ _ _).mp y.property).symm

/-- Only the term with square of order zero on J(n) survives. -/
theorem control_square (n d k : ℕ) (h : n < d) (hk : d - n = k) :
    (H (J n)).sq k d (control n d h) = control n (d + k) (by omega) := by
  apply Subtype.ext
  funext c
  change tensorSq (J n).toSquareAction k d
    (tensorPure _ d ⟨n, by omega⟩ (topCoefficient n)) c =
      tensorPure (J n).toSquareAction (d + k) ⟨n, by omega⟩ (topCoefficient n) c
  rw [tensorSq_pure, tensorPure, LinearMap.single_apply]
  rcases lt_trichotomy c.val n with hc | hc | hc
  · rw [Pi.single_eq_of_ne (fun e => hc.ne (congrArg Fin.val e))]
    simp [tensorBlock, Nat.not_le_of_lt hc]
  · have e : c = ⟨n, by clear hc c; omega⟩ := Fin.ext hc
    subst c
    rw [Pi.single_eq_same]
    have hs : sqTo (J n).toSquareAction n n (topCoefficient n) = topCoefficient n :=
      (sqTo_add _ n 0 _).trans ((J n).sq_zero n _)
    simp [tensorBlock, hk, hs]
  · exact (subsingleton_grade hc).elim _ _

/-- Starting in degree n+1, the r-th class has polynomial exponent 2^r.
Each positive square of that order produces exactly the next nonzero class. -/
example (n r : ℕ) :
    0 < (2 : ℕ) ^ r ∧
    control n (n + 2 ^ r) (Nat.lt_add_of_pos_right (by positivity)) ≠ 0 ∧
    (show n + 2 ^ r + 2 ^ r = n + 2 ^ (r + 1) by rw [pow_succ, mul_two, Nat.add_assoc]) ▸
      (H (J n)).sq (2 ^ r) (n + 2 ^ r)
        (control n (n + 2 ^ r) (Nat.lt_add_of_pos_right (by positivity))) =
      control n (n + 2 ^ (r + 1)) (Nat.lt_add_of_pos_right (by positivity)) := by
  refine ⟨by positivity, control_ne_zero _ _ _, ?_⟩
  rw [control_square _ _ _ _ (Nat.add_sub_cancel_left _ _)]
  suffices ∀ d e (hd : n < d) (he : n < e) (h : d = e),
      (h ▸ control n d hd : (H (J n)).grade e) = control n e he from
    this _ _ _ _ _
  intro d e hd he h
  subst e
  rfl

end HigherToposTheory.WielandUnstableSquares.TensorResolution
