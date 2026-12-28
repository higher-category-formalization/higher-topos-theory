module

public import HigherToposTheory.Chapter7.WielandJointTowerPropagate
public import HigherToposTheory.Chapter7.WielandJointTowerSequence
import HigherToposTheory.Chapter7.WielandTargetStepLink
import all HigherToposTheory.Chapter7.WielandJointTowerSequence
import all HigherToposTheory.Chapter7.WielandJointTowerData

/-!
# Extending comparisons by joint generation

In the tower for HTT Warning 7.2.2.31, test generation only on links
admitting a compatible attachment and a strict lift of the same comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- Joint generation for compatible links carrying the given comparison. -/
def JointGeneration (M : UnstableModule) (t : ℕ) {Z : SSet.{0}} (z : Z _⦋0⦌) : Prop :=
  ∀ s (U : Compared M t z s) (B : GeometricStage M t (s + 1)) (L : StageLink U.A B),
    StageCompatible M (s + 1) t B.x B.f B.point →
    ∀ b : PMap z (fiberPoint B.f B.x _ B.point),
      b.map ≫ fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _) ≫ L.e.iso.hom = U.j.map →
      (∀ n, Function.Surjective (pointPullLinear b n)) → Generated U B L

/-- The stage test provides a strict comparison. Joint generation then supplies
the kernel equality needed to repeat the construction. -/
theorem extends_of_generated (h : JointGeneration M t z) : Extends M t z := by
  intro s U
  obtain ⟨B, L, hb, b, he, hs, hs'⟩ :=
    TargetStep.exists_link U.A U.compatible z U.j U.surj U.ker
  refine propagate U B L hb b ?_ hs' (h s U B L hb b he hs)
  change (b.map ≫ fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _)) ≫ L.e.iso.hom = U.j.map
  rw [Category.assoc, he]

end HigherToposTheory.WielandTower.JointTower
