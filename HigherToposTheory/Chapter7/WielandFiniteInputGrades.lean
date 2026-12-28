module

public import HigherToposTheory.Chapter7.WielandFiniteInputEvaluate
public import HigherToposTheory.Chapter7.WielandPointInjective

/-!
# Finiteness of pointed mod-two cohomology in a single degree

Only the simplices in the given degree need to form a finite set.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower.FiniteInput

open SimplicialSteenrod

/-- Finitely many `n`-simplices give finitely many pointed cohomology classes
in degree `n`, including degree zero. -/
theorem finite_pointH {X : SSet.{0}} (x : X _⦋0⦌) (n : ℕ) [Finite (X _⦋n⦌)] :
    Finite (PointH x n) := by
  have hfinite := Finite.of_injective _ (eval_injective X n)
  have : Finite (Mod2Cohomology X n) := Quotient.finite (cocycleSetoid X n)
  exact Finite.of_injective _ (forgetPoint_injective x n)

end HigherToposTheory.WielandTower.FiniteInput
