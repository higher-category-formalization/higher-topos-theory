module

public import HigherToposTheory.Chapter7.WielandMixedNextData
import HigherToposTheory.Chapter7.WielandMixedNextBridge
import HigherToposTheory.Chapter7.WielandMixedNextLeft
import HigherToposTheory.Chapter7.WielandMixedNextTriangle

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.MixedNext

variable {X Y : SSet.{0}} {k : ℕ}

/-- Interchanging the two adjacent degeneracies gives the same primitive. -/
theorem flip_primitive (F : MixedNext X Y k) (a : X _⦋k+2⦌) (b : Y _⦋k+2⦌) :
    F.val (X.σ 1 a) (Y.σ 0 b) = F.primitive a b := by
  have h₀ : Y.δ 0 (Y.σ 2 b) = Y.σ 1 (Y.δ 0 b) :=
    Y.δ_comp_σ_of_le_apply (i := 0) (j := 1) (Fin.zero_le _) b
  have h₁ : Y.δ 1 (Y.σ 2 b) = Y.σ 1 (Y.δ 1 b) :=
    Y.δ_comp_σ_of_le_apply (i := 1) (j := 1) le_rfl b
  have h := F.triangle a b
  rw [F.bridge, F.left_split, h₀, h₁, primitive, primitive, F.right, F.right,
    add_zero, add_zero] at h
  exact CharTwo.add_eq_zero.mp h

end HigherToposTheory.WielandTower.MixedNext
