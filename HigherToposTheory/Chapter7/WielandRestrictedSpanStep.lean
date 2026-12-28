module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanSpan
public import HigherToposTheory.Chapter7.WielandReachJointLocal
import all HigherToposTheory.Chapter7.WielandReachJointLocal
import all HigherToposTheory.Chapter7.WielandJointTowerPropagate

/-!
# Extending a Wieland comparison by restricted generation

For HTT Warning 7.2.2.31, a successor may also use generators that vanish
upon restriction to its mapping fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

open WielandUnstableSquares WielandUnstableSquares.TensorResolution JointTower ReachJoint

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A compatible successor with a strict lift, surjective base pullback and
generation modulo the kernel of fiber restriction. -/
def Step (U : Compared M t z s) : Prop :=
  ∃ (B : GeometricStage M t (s + 1)) (L : StageLink U.A B),
    StageCompatible M (s + 1) t B.x B.f B.point ∧
    ∃ b : PMap z (fiberPoint B.f B.x _ B.point),
      (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.e.iso.hom = U.j.map ∧
      (∀ n, Function.Surjective (pointPullLinear (b.comp (projection B) (by simp)) n)) ∧
      ∀ n a, Span (RelativeMorphism.ofSimplex₀ L.p B.x U.A.x L.point) B.f B.point n a

/-- Joint generation already supplies every required generator. -/
theorem of_local {U : Compared M t z s} (h : LocalStep U) : Step U := by
  obtain ⟨B, L, hb, b, he, hs, hg⟩ := h
  exact ⟨B, L, hb, b, he, hs, span_of_joint hg⟩

end HigherToposTheory.WielandTower.RestrictedSpan
