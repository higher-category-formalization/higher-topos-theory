module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandCocycle
public import HigherToposTheory.Chapter7.WielandGEMBoundary

/-!
# Relative boundaries on the mod-two cyclic nerve

In the Sullivan argument for HTT Warning 7.2.2.31, alternating evaluation
detects relative boundaries at the vertex in every degree, including zero.
-/

public section

open CategoryTheory HigherToposTheory.ClassifyingSteenrod

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A cocycle on the cyclic nerve is a boundary relative to its vertex exactly
when it vanishes on the alternating simplex. -/
theorem isRelBoundary_emEval_cyclic_iff {m : ℕ} (f : B2 ⟶ EM m) :
    IsRelBoundary (.ofSimplex b2) m (emEval f) ↔ evalAlt f = 0 := by
  rw [← relCylinder_emZero_iff]
  constructor
  · rintro ⟨H, h₀, h₁, _⟩
    have h : SSet.Homotopy (emZero m) f :=
      ⟨H, h₀, h₁, by ext ⟨n⟩ ⟨⟨x, hx⟩, _⟩; exact hx.elim⟩
    exact (evalAlt_eq_of_homotopy h).symm
  · intro h
    have hf : f = emZero m :=
      (cocycle_eq_smul_barCocycle2 f).trans (by
        rw [h]
        exact (cocycle_eq_smul_barCocycle2 (emZero m : B2 ⟶ EM m)).symm)
    rw [hf]
    exact RelCylinder.refl _ _

/-- The same criterion for a normalized cycle, evaluated directly as a cochain. -/
theorem isRelBoundary_nCycle_cyclic_iff {m : ℕ} (c : NCycle B2 m) :
    IsRelBoundary (.ofSimplex b2) m c.val.val ↔ c.val.val (altSimplex m) = 0 := by
  obtain ⟨f, rfl⟩ := (cycleEquiv B2 m).surjective c
  exact isRelBoundary_emEval_cyclic_iff f

end HigherToposTheory.WielandTower
