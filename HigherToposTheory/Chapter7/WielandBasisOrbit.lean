module

public import HigherToposTheory.Chapter7.WielandBasisBase

/-!
# Orbit representatives for reduced permutation tuples
-/

@[expose] public section

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange CategoryTheory CategoryTheory.Limits SSet

variable {n : ℕ}

/-- Each reduced tuple is the unique translate of a based tuple by its first vertex. -/
def orbit (n : ℕ) : Exchange.S × Based n ≃ {x : Tuple n // Reduced x} where
  toFun z := ⟨move z.1 z.2.val, fun i h => z.2.property.2 i (mul_left_cancel h)⟩
  invFun x := (x.val 0, ⟨move (x.val 0)⁻¹ x.val, inv_mul_cancel _,
    fun i h => x.property i (mul_left_cancel h)⟩)
  left_inv z := by
    have h : move z.1 z.2.val 0 = z.1 := by simp [move, z.2.property.1]
    exact Prod.ext h (Subtype.ext (funext fun i => by
      change (move z.1 z.2.val 0)⁻¹ * (z.1 * z.2.val i) = z.2.val i
      rw [h, inv_mul_cancel_left]))
  right_inv x := Subtype.ext (funext fun _ => mul_inv_cancel_left _ _)

@[simp]
theorem orbit_apply (z : Exchange.S × Based n) : (orbit n z).val = move z.1 z.2.val := rfl

end HigherToposTheory.WielandTower.ShuffleBasis
