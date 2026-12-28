module

public import HigherToposTheory.Chapter7.WielandWeightedBoundary
public import HigherToposTheory.Chapter7.WielandSpecializeExtension

/-!
# An equivariant extension of the weighted nested operations

The six binary faces and two permutation identities imply both
compatibility conditions on the prescription.
-/

@[expose] public section

open CategoryTheory

namespace HigherToposTheory.WielandTower.ShuffleWeight.Sum
open Exchange FourOp FourOp.Permutation

variable (B : Nested complex) (hf : Faces B) (ha : Diagonal B rho) (hb : Flip B rho)

/-- The weight vanishes outside the shuffle range. -/
theorem support (n p : ℕ) (hp : n < p) : prescribed B n p = 0 := by
  rw [prescribed, dite_eq_right (Nat.not_le.mpr hp)]

/-- Realize the two shuffle boundary terms in the operation complex. -/
noncomputable def prescription : Specialize.Prescription where
  D := prescribed B
  support := support B
  boundary := boundary B rho hf ha hb

include hf ha hb in
/-- The translates of every weighted shuffle are prescribed simultaneously. -/
theorem extension :
    ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
      ∀ n p, image n p ≫ F.f n = prescribed B n p :=
  Specialize.extension (prescription B hf ha hb)

end HigherToposTheory.WielandTower.ShuffleWeight.Sum
