module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Coefficients of pointed cocycles on the cyclic nerve

The alternating simplex in degree zero is the basepoint, so pointed maps
contribute only positive-degree coordinates to the Wieland tower comparison.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- Evaluate a pointed cocycle on the alternating simplex. -/
def cyclicCoefficient {m : ℕ} (f : B2 ⟶ EM m) (hf : f.app _ b2 = zeroVertex (ZMod 2) m) :
    {a : ZMod 2 // m = 0 → a = 0} := by
  refine ⟨evalAlt f, ?_⟩
  rintro rfl
  unfold evalAlt
  rw [show altSimplex 0 = b2 from b2_ext fun i ↦ Fin.elim0 i, hf]
  rfl

@[simp]
theorem cyclicCoefficient_zero (m : ℕ) :
    cyclicCoefficient (emZero m) rfl = ⟨0, fun _ ↦ rfl⟩ := rfl

/-- A single coefficient determines the pointed map before passing to homotopy classes. -/
theorem eq_of_cyclicCoefficient_eq {m : ℕ} {f g : B2 ⟶ EM m}
    {hf : f.app _ b2 = zeroVertex (ZMod 2) m} {hg : g.app _ b2 = zeroVertex (ZMod 2) m}
    (h : cyclicCoefficient f hf = cyclicCoefficient g hg) : f = g := by
  have he : evalAlt f = evalAlt g := congrArg Subtype.val h
  rw [cocycle_eq_smul_barCocycle2 f, cocycle_eq_smul_barCocycle2 g, he]

end HigherToposTheory.WielandTower
