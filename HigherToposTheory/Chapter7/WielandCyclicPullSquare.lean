module

public import HigherToposTheory.Chapter7.WielandCyclicCoefficient
public import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Detecting zero cocycles on the cyclic nerve

The top square preserves the alternating coefficient. This lets the bounded
cohomology argument descend from degree `n + n` to degree `n`. In degree zero
pointedness alone forces the coefficient to vanish.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.CyclicPull

open ClassifyingSteenrod SimplicialEilenbergMacLane SimplicialSteenrod

/-- The top square reflects strict vanishing on the order-two cyclic nerve. -/
theorem top_reflect {n : ℕ} (f : B2 ⟶ EM n)
    (h : f ≫ steenrodSq n n = emZero (n + n)) : f = emZero n := by
  have he := evalAlt_steenrodSq n n f
  rw [h, Nat.choose_self, Nat.cast_one, one_mul] at he
  rw [cocycle_eq_smul_barCocycle2 f, ← he]
  exact (cocycle_eq_smul_barCocycle2 (emZero n : B2 ⟶ EM n)).symm

/-- A pointed degree-zero cocycle on the cyclic nerve vanishes strictly. -/
theorem pointed_zero (f : B2 ⟶ EM 0)
    (hf : f.app _ b2 = zeroVertex (ZMod 2) 0) : f = emZero 0 :=
  eq_of_cyclicCoefficient_eq (hf := hf) (hg := rfl)
    (Subtype.ext ((cyclicCoefficient f hf).property rfl))

end HigherToposTheory.WielandTower.CyclicPull
