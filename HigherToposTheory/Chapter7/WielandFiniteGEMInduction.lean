module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData

/-!
# Binary splittings of finite products

For HTT Warning 7.2.2.31, use embeddings to track the coordinates that remain
after each split. The choice of the next coordinate can depend on the subfamily.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedCup SeedKernel JointTower StartTower

/-- Every nonempty finite subfamily admits generation from one factor and the rest. -/
@[expose] def Splits {ι : Type} (e : ι → ℕ) : Prop :=
  ∀ (α : Type) [Finite α] (f : α ↪ ι), Nonempty α → ∃ i, Binary (fun j => e (f j)) i

end HigherToposTheory.WielandTower.FiniteGEM
