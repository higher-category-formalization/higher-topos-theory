module

public import HigherToposTheory.Chapter7.WielandReachJointLocal
public import HigherToposTheory.Chapter7.WielandJointTowerAssembly
import HigherToposTheory.Chapter7.WielandTargetStepLink
import all HigherToposTheory.Chapter7.WielandReachJointLocal
import all HigherToposTheory.Chapter7.WielandJointTowerAssembly

/-!
# Universal joint generation supplies the local Wieland step

For HTT Warning 7.2.2.31, retain the strict lift used in
`JointTower.extends_of_generated` before propagating the comparison kernel.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ReachJoint

open WielandUnstableSquares WielandUnstableSquares.TensorResolution JointTower

variable {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌} {s : ℕ}

/-- Universal joint generation applies to the compatible lift of any comparison. -/
theorem local_of_joint (V : Compared M t z s) (hg : JointGeneration M t z) : LocalStep V := by
  obtain ⟨B, L, hb, b, he, hs, hs'⟩ :=
    TargetStep.exists_link V.A V.compatible z V.j V.surj V.ker
  refine ⟨B, L, hb, b, ?_, hs', hg s V B L hb b he hs⟩
  change (b.map ≫ fiberProj B.f (gemPoint _) (pathStart _) (pathEnd _)) ≫ L.e.iso.hom = V.j.map
  rw [Category.assoc, he]

end HigherToposTheory.WielandTower.ReachJoint
