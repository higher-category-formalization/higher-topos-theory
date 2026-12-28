module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedBasisTest

/-!
# The mixed product test for at most one retained coordinate

For HTT Warning 7.2.2.31, evaluating a retained coordinate at the zero
shift recovers its homogeneous class, including the degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel SeedCup SeedBasis GEMBasis StartTower JointTower

variable {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- With at most one retained coordinate, no distinct pair needs testing. -/
theorem mixed_single {E : Evaluated z} (D : Split E) (S : ∀ k, Set (PointH z k))
    [Subsingleton (Subtype (keep S))] : Mixed D S := by
  intro p q a ha b hb hne
  let i : Subtype (keep S) := ⟨⟨p, fun _ => a⟩, ha⟩
  let j : Subtype (keep S) := ⟨⟨q, fun _ => b⟩, hb⟩
  exact (hne (congrArg (fun t : Subtype (keep S) =>
    (⟨t.val.1, t.val.2 (Nat.zero_le _)⟩ : Σ k, PointH z k)) (Subsingleton.elim i j))).elim

end HigherToposTheory.WielandTower.SingleGEM
