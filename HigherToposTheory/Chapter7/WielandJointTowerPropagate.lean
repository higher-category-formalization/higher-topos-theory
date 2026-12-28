module

public import HigherToposTheory.Chapter7.WielandJointTowerData
public import HigherToposTheory.Chapter7.WielandJointGeneration

/-!
# Propagation along a jointly generated stage link

For HTT Warning 7.2.2.31, a strict comparison over the preceding fiber
transports the old kernel equality to the stage link. Joint generation then
gives the kernel equality for the new comparison.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Every pointed class on the new stage pulls back from the product of the
preceding stage and the new attaching space. -/
def Generated (U : Compared M t z s) (B : GeometricStage M t (s + 1))
    (L : StageLink U.A B) : Prop :=
  ∀ n, Function.Surjective (pointPullLinear (Y := U.A.X ⊗ _)
    (jointMap (RelativeMorphism.ofSimplex₀ L.p B.x U.A.x L.point) B.f B.point) n)

end HigherToposTheory.WielandTower.JointTower
