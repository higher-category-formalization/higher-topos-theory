module

public import HigherToposTheory.Chapter7.WielandJointTowerPropagate

/-!
# A local generation test for the Wieland tower

For HTT Warning 7.2.2.31, it suffices at a given comparison to find one
compatible link with a strict lift and joint generation.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ReachJoint

open WielandUnstableSquares WielandUnstableSquares.TensorResolution JointTower

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A strict lift to a jointly generated successor whose base map induces
surjections on pointed cohomology. -/
def LocalStep (V : Compared M t z s) : Prop :=
  ∃ (B : GeometricStage M t (s + 1)) (L : StageLink V.A B),
    StageCompatible M (s + 1) t B.x B.f B.point ∧
    ∃ b : PMap z (fiberPoint B.f B.x _ B.point),
      (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.e.iso.hom = V.j.map ∧
      (∀ n, Function.Surjective (pointPullLinear (b.comp (projection B) (by simp)) n)) ∧
      Generated V B L

/-- Kernel propagation turns the chosen lift into a successor comparison. -/
theorem LocalStep.extend {V : Compared M t z s} (h : LocalStep V) :
    ∃ W : Compared M t z (s + 1), ∃ l : StageLink V.A W.A, Follows V W l := by
  obtain ⟨B, L, hb, b, he, hs, hg⟩ := h
  exact propagate V B L hb b he hs hg

end HigherToposTheory.WielandTower.ReachJoint
