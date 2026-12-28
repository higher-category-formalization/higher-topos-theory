module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite supports in mod-two cycle detection

For HTT Warning 7.2.2.31, relations among boundary evaluations can be
tested on finite subsets even when the set of simplices is infinite.
-/

namespace HigherToposTheory.WielandTower.FreeCycle

/-- Over the two-element field, every coefficient on the support is one. -/
public theorem lift_support {I V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (a : I → V) (u : I →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2) a u = ∑ i ∈ u.support, a i := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have binary : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  rw [binary _ (Finsupp.mem_support_iff.mp hi), one_smul]

end HigherToposTheory.WielandTower.FreeCycle
