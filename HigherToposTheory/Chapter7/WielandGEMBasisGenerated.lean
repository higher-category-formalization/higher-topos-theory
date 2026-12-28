module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedCupMultiply

/-!
# Generation by the coordinates of a product

For HTT Warning 7.2.2.31, the generation hypothesis can be imposed on the
product indexed by a chosen spanning family. A multiplicative splitting
then needs to capture only the pullbacks of the coordinate classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedKernel JointTower StartTower SeedCup

/-- The coordinate classes generate pointed cohomology under sums, squares and cup products. -/
@[expose] def Generates {ι : Type} (e : ι → ℕ) : Prop :=
  ∀ k a, Hull (fun n b => ∃ i : ι, ∃ h : e i = n,
    cast (congrArg (PointH (gemPoint e)) h) (cls e i) = b) k a

end HigherToposTheory.WielandTower.GEMBasis
