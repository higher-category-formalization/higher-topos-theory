module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandEMPositive
public import HigherToposTheory.Chapter7.WielandEMTranslate

/-!
# Homotopy invariance of evaluation on a mod-two cycle

For the mixed test in HTT Warning 7.2.2.31, a finite sum of evaluations
descends to pointed classes whenever it vanishes on coboundaries.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A pointed cylinder makes the sum of its endpoint cocycles a coboundary.
Thus the two endpoints have the same evaluation on a cycle. -/
theorem cycle_invariant {X : SSet.{0}} {m : ℕ} {ι : Type} [Fintype ι]
    (x : X _⦋0⦌) (σ : ι → X _⦋m + 1⦌)
    (hσ : ∀ c : X ⟶ cochains (ZMod 2) m,
      ∑ i, emEval (c ≫ coboundaryToCocycles (ZMod 2) m) (σ i) = 0)
    (f g : X ⟶ EM (m + 1)) (h : RelCylinder (.ofSimplex x) f g) :
    (∑ i, emEval f (σ i)) = ∑ i, emEval g (σ i) := by
  rw [relCylinder_iff_emZero_emAdd, relCylinder_emZero_succ_iff] at h
  obtain ⟨c, _, hc⟩ := h
  have hsum := hσ c
  rw [hc] at hsum
  rw [← sub_eq_zero, sub_eq_add_neg, ZMod.neg_eq_self_mod_two]
  simpa only [emEval_emAdd, Finset.sum_add_distrib] using hsum

end HigherToposTheory.WielandTower
