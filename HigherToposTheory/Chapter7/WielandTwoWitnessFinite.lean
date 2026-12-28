module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Finiteness of the two-simplex witness for HTT Warning 7.2.2.31
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoWitness

/-- Two 2-simplices generate a finite subcomplex, even when the ambient space is infinite. -/
public theorem finite_pair {X : SSet.{0}} (a b : X _⦋2⦌) :
    SSet.Finite ((Subcomplex.ofSimplex a ⊔ Subcomplex.ofSimplex b : X.Subcomplex).toSSet) := by
  rw [sup_eq_iSup, SSet.finite_iSup_iff]
  intro i
  cases i <;> simp only [Bool.cond_false, Bool.cond_true] <;> infer_instance

end HigherToposTheory.WielandTower.TwoWitness
