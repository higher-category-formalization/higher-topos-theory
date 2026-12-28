module

public import HigherToposTheory.Chapter7.CyclicNerveSquares
public import HigherToposTheory.Chapter7.WielandCyclicRealization

/-!
# Pointed squares on the cyclic nerve

The existing simplicial square preserves the zero vertex. On the alternating
simplex it multiplies the coefficient by the mod-two binomial coefficient.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- Squares preserve the basepoint, including in degree zero. -/
theorem steenrodSq_point (i n : ℕ) :
    (steenrodSq i n).app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (n + i) := by
  cases i with
  | zero => rw [steenrodSq_zero]; rfl
  | succ i => exact @Subsingleton.elim _ (subsingleton_cocycles_obj (by omega)) _ _

/-- The cyclic coefficient formula holds for all indices, also above the unstable range. -/
theorem evalAlt_steenrodSq (i n : ℕ) (f : B2 ⟶ EM n) :
    evalAlt (f ≫ steenrodSq i n) = (Nat.choose n i : ZMod 2) * evalAlt f := by
  calc
    _ = evalAlt (smulCocycle (evalAlt f) (barCocycle2 n) ≫ steenrodSq i n) :=
      congrArg (fun c => evalAlt (c ≫ steenrodSq i n)) (cocycle_eq_smul_barCocycle2 f)
    _ = _ := by
      rw [smulCocycle_comp_steenrodSq, barCocycle2_comp_steenrodSq,
        evalAlt_smulCocycle, evalAlt_smulCocycle, evalAlt_barCocycle2, mul_one, mul_comm]

/-- The operation carries the chosen representative to the chosen representative strictly. -/
theorem realizeCoefficient_steenrodSq (i n : ℕ) (a : {z : ZMod 2 // n = 0 → z = 0})
    (b : {z : ZMod 2 // n + i = 0 → z = 0})
    (h : b.val = (Nat.choose n i : ZMod 2) * a.val) :
    realizeCoefficient n a ≫ steenrodSq i n = realizeCoefficient (n + i) b := by
  rw [cocycle_eq_smul_barCocycle2 (realizeCoefficient n a ≫ steenrodSq i n),
    evalAlt_steenrodSq, evalAlt_realizeCoefficient, ← h]
  rfl

end HigherToposTheory.WielandTower
