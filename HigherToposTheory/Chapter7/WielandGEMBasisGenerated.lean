module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
public import HigherToposTheory.Chapter7.WielandSeedCupMultiply
import HigherToposTheory.Chapter7.WielandSeedCupPull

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

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- If the pulled-back coordinates lie in the split image, so do all generated classes. -/
theorem pull_generated (D : Split E) {ι : Type} (e : ι → ℕ)
    (p : PMap (fiberPoint E.R.stage.f E.R.stage.x _ E.R.stage.point) (gemPoint e))
    (hg : Generates e) (hm : Multiplicative D)
    (hc : ∀ i, D.Image (e i) (pointPullLinear p (e i) (cls e i))) :
    ∀ k a, D.Image k (pointPullLinear p k a) := by
  intro k a
  refine pull_hull p D.Image (Split.Image.zero D) (fun _ _ _ ha hb => ha.add hb)
    (fun _ _ ha i => ha.square i) ((multiplicative_iff D).mp hm) _ ?_ k a (hg k a)
  rintro _ _ ⟨i, rfl, rfl⟩
  exact hc i

end HigherToposTheory.WielandTower.GEMBasis
