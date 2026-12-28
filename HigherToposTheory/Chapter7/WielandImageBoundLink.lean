module

public import HigherToposTheory.Chapter7.WielandImageBoundCount
public import HigherToposTheory.Chapter7.WielandRestrictedSpanIteration
import HigherToposTheory.Chapter7.WielandImageBoundCriterion
import HigherToposTheory.Chapter7.WielandJointTowerIso
import all HigherToposTheory.Chapter7.WielandRestrictedSpanStep

/-!
# Bounding the image of restriction at a Wieland tower link

For HTT Warning 7.2.2.31, measure the image of pullback to the successor's
mapping fiber against the pointed cohomology of the comparison source.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open WielandUnstableSquares WielandUnstableSquares.TensorResolution JointTower ReachJoint
  RestrictedSpan

variable {M : UnstableModule} {t s : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}

/-- A compatible successor with a strict lift, surjective base pullback and
an injection of the restriction image into the source cohomology in each degree. -/
def Bounded (U : Compared M t z s) : Prop :=
  ∃ (B : GeometricStage M t (s + 1)) (L : StageLink U.A B),
    StageCompatible M (s + 1) t B.x B.f B.point ∧
    ∃ b : PMap z (fiberPoint B.f B.x _ B.point),
      (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.e.iso.hom = U.j.map ∧
      (∀ n, Function.Surjective (pointPullLinear (b.comp (projection B) (by simp)) n)) ∧
      ∀ n, Small (pointPullLinear (projection B) n) (PointH z n)

/-- With finite pointed cohomology in each degree, the image bound is equivalent
to generation modulo the kernel of restriction for the same lift. -/
theorem bounded_iff {U : Compared M t z s} (hfin : ∀ n, Finite (PointH z n)) :
    Bounded U ↔ Step U := by
  unfold Bounded Step
  refine exists_congr fun B => exists_congr fun L => and_congr_right fun _ =>
    exists_congr fun b => and_congr_right fun he => and_congr_right fun hs => ?_
  let π := RelativeMorphism.ofSimplex₀ L.p B.x U.A.x L.point
  have hover : (b.comp (projection B) (by simp) : PMap z B.x).comp π (by simp) = U.base := by
    apply RelativeMorphism.ext
    change (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.p = U.base.map
    rw [← L.e.over, ← Category.assoc, he]
    rfl
  unfold projection at hover
  refine small_iff_span π B.f B.point b hfin hs ?_ ?_
  · rw [hover]
    exact fun n => (U.ker n).trans (projection_ker L n)
  · rw [hover]
    exact U.surj

end HigherToposTheory.WielandTower.ImageBound
