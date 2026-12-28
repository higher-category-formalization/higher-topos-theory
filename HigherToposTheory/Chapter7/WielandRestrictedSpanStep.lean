module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanRestriction
public import HigherToposTheory.Chapter7.WielandReachJointLocal
import all HigherToposTheory.Chapter7.WielandReachJointLocal
import all HigherToposTheory.Chapter7.WielandJointTowerPropagate
import HigherToposTheory.Chapter7.WielandJointTowerIso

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

/-- The restricted span suffices to propagate the kernel equality to the successor. -/
theorem Step.extend {U : Compared M t z s} (h : Step U) :
    ∃ W : Compared M t z (s + 1), ∃ l : StageLink U.A W.A, Follows U W l := by
  obtain ⟨B, L, hb, b, he, hs, hg⟩ := h
  let π := RelativeMorphism.ofSimplex₀ L.p B.x U.A.x L.point
  have hover : (b.comp (projection B) (by simp) : PMap z B.x).comp π (by simp) = U.base := by
    apply RelativeMorphism.ext
    change (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.p = U.base.map
    rw [← L.e.over, ← Category.assoc, he]
    rfl
  refine ⟨⟨B, hb, b, hs, ?_⟩, L, he⟩
  refine span_kernel_step π B.f B.point b ?_ hg
  intro n
  exact (congrArg (fun g : PMap z U.A.x => LinearMap.ker (pointPullLinear g n)) hover).trans <|
    (U.ker n).trans (projection_ker L n)

end HigherToposTheory.WielandTower.RestrictedSpan
