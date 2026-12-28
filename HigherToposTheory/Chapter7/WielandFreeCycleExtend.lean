module

public import HigherToposTheory.Chapter7.WielandFreeCycleFactor
public import HigherToposTheory.Chapter7.WielandFreeCycleLift

/-!
# Extending mod-two evaluations

For cycle detection in HTT Warning 7.2.2.31, the boundary columns can be
indexed by an infinite set of simplices. Each linear relation among them
still has finite support.
-/

namespace HigherToposTheory.WielandTower.FreeCycle

/-- Values respecting every finite vanishing sum extend to a linear functional. -/
public theorem extend {I V : Type} [AddCommGroup V] [Module (ZMod 2) V]
    (a : I → V) (b : I → ZMod 2)
    (h : ∀ s : Finset I, ∑ i ∈ s, a i = 0 → ∑ i ∈ s, b i = 0) :
    ∃ L : V →ₗ[ZMod 2] ZMod 2, ∀ i, L (a i) = b i := by
  have hker : LinearMap.ker (Finsupp.linearCombination (ZMod 2) a) ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2) b) := by
    intro u hu
    rw [LinearMap.mem_ker, lift_support] at hu ⊢
    exact h u.support hu
  obtain ⟨L, hL⟩ := factor _ _ hker
  refine ⟨L, fun i => ?_⟩
  simpa only [Finsupp.linearCombination_single, one_smul] using hL (Finsupp.single i 1)

end HigherToposTheory.WielandTower.FreeCycle
