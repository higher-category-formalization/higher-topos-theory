module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Pointed representatives for coefficients on the cyclic nerve

Each positive-degree coordinate can be chosen freely. In degree zero the
coefficient must vanish for the representative to preserve the basepoint.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

variable (m : ℕ) (a : {a : ZMod 2 // m = 0 → a = 0})

/-- Represent a coefficient by the corresponding multiple of the bar cocycle. -/
def realizeCoefficient : B2 ⟶ EM m :=
  smulCocycle a.val (barCocycle2 m)

/-- The representative sends the unique vertex of the cyclic nerve to zero. -/
theorem realizeCoefficient_point :
    (realizeCoefficient m a).app _ b2 = zeroVertex (ZMod 2) m := by
  cases m with
  | zero =>
    rw [realizeCoefficient, a.property rfl, smulCocycle_zero]
    rfl
  | succ n =>
    exact @Subsingleton.elim _ (subsingleton_cocycles_obj (Nat.zero_lt_succ n)) _ _

/-- Evaluation on the alternating simplex recovers the chosen coefficient. -/
theorem evalAlt_realizeCoefficient : evalAlt (realizeCoefficient m a) = a.val := by
  rw [realizeCoefficient, evalAlt_smulCocycle, evalAlt_barCocycle2, mul_one]

end HigherToposTheory.WielandTower
