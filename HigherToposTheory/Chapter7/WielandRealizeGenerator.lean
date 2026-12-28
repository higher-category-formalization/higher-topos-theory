module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Realizing free generators by projection

For the shifted products in HTT Warning 7.2.2.31, projection selects the
same coordinate on cyclic classes and on their chosen loop representatives.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- Projection realizes a generator at every shift, including truncated degrees. -/
theorem realizes_gen {ι : Type} (d : ι → ℕ) (t : ℕ) (i : ι) :
    Realizes d t (d i) (freeGen d i) (gemProjection (fun j => d j - t) i) where
  point := rfl
  coeff a := by
    rw [opValue, tupleHomEquiv_gen, Equiv.symm_apply_apply]
    exact congrArg (fun b => (b i).val) ((cyclicMapEquiv (fun j => d j - t)).apply_symm_apply a)
  loops a := by
    simp only [tupleLoop, gemLift_projection, loopValue, opValue, tupleHomEquiv_gen,
      Equiv.symm_apply_apply]
    exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower
