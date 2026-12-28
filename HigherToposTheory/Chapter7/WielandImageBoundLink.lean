module

public import HigherToposTheory.Chapter7.WielandImageBoundCount
public import HigherToposTheory.Chapter7.WielandRestrictedSpanIteration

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

end HigherToposTheory.WielandTower.ImageBound
