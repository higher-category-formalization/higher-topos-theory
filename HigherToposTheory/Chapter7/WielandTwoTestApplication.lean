module

public import HigherToposTheory.Chapter7.WielandTwoTestDet
public import HigherToposTheory.Chapter7.WielandTwoWitnessApplication
public import HigherToposTheory.Chapter7.WielandSeedKernelChoose

/-!
# Failure of the unshifted kernel condition on a finite reduced input

Two spherical classes suffice for this obstruction to an auxiliary comparison
in the study of HTT Warning 7.2.2.31. The input need not have torsion homotopy
groups. The argument concerns the unshifted seed only.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoTest

open SeedKernel SimplicialEilenbergMacLane

/-- The determinant test rules out the kernel condition for every evaluated seed. -/
theorem obstruction {X : SSet.{0}} {x : X _⦋0⦌} {s t : X _⦋2⦌}
    (hs : SquareProbe.Spherical x s) (ht : SquareProbe.Spherical x t)
    (p q : X ⟶ EM 2) (hp : p.app _ x = zeroVertex (ZMod 2) 2)
    (hq : q.app _ x = zeroVertex (ZMod 2) 2)
    (hps : emEval p s = 1) (hpt : emEval p t = 0)
    (hqs : emEval q s = 0) (hqt : emEval q t = 1)
    (E : Evaluated x) : ¬ E.R.Kernel := by
  intro hk
  have h := scalar E hk hs ht p q hp hq
  rw [hps, hpt, hqs, hqt, mul_one, mul_zero] at h
  exact one_ne_zero h

/-- Even on a finite input with boundary fillers through dimension two,
no unshifted evaluated seed can satisfy the kernel condition in general. -/
theorem finite_obstruction :
    ∃ (X : SSet.{0}) (x : X _⦋0⦌), SSet.Finite X ∧
      (∀ n, n < 2 → Subsingleton (X _⦋n⦌)) ∧
      (∀ n, n ≤ 2 → ∀ h : (∂Δ[n] : SSet.{0}) ⟶ X, ∃ j : Δ[n] ⟶ X, (boundary n).ι ≫ j = h) ∧
      Nonempty (Evaluated x) ∧ ∀ E : Evaluated x, ¬ E.R.Kernel := by
  obtain ⟨X, x, s, t, p, q, hf, hl, hb, hs, hp, hq, hps, hpt, hqs, hqt⟩ :=
    TwoWitness.exists_pair
  exact ⟨X, x, hf, hl, hb, exists_evaluated x, obstruction (hs s) (hs t) p q hp hq hps hpt hqs hqt⟩

end HigherToposTheory.WielandTower.TwoTest
