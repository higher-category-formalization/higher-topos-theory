module

public import HigherToposTheory.Chapter7.WielandCycleDetectDecode
public import HigherToposTheory.Chapter7.WielandCycleDetectExtend

/-!
# Representing pointed cohomology functionals by simplex evaluations

For the Wieland example in HTT Warning 7.2.2.31, only the simplices in the
degree of the functional need to form a finite set.
-/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CycleDetect

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {x : X _⦋0⦌} {n : ℕ}

/-- One finite set of simplices computes the functional on every pointed representative. -/
public theorem represent [Finite (X _⦋n + 1⦌)] (L : PointH x (n + 1) →ₗ[ZMod 2] ZMod 2) :
    ∃ t : Finset (X _⦋n + 1⦌), ∀ (f : X ⟶ EM (n + 1))
      (hf : f.app _ x = zeroVertex (ZMod 2) (n + 1)),
      L (pointRep x f hf) = ∑ i ∈ t, emEval f i := by
  obtain ⟨t, ht⟩ := extend_sum (coords X (n + 1)) (L.comp (decode x n))
  refine ⟨t, fun f hf => ?_⟩
  simpa only [LinearMap.comp_apply, decode_vec x f hf, vec_val] using ht (vec f)

end HigherToposTheory.WielandTower.CycleDetect
