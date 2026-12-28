module

public import HigherToposTheory.Chapter7.WielandJointTowerData
public import HigherToposTheory.Chapter7.WielandJointGeneration
import HigherToposTheory.Chapter7.WielandJointTowerIso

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

/-- A strict lift with surjective base pullback extends the comparison
whenever the new stage is jointly generated. -/
theorem propagate (U : Compared M t z s) (B : GeometricStage M t (s + 1))
    (L : StageLink U.A B) (hb : StageCompatible M (s + 1) t B.x B.f B.point)
    (b : PMap z (fiberPoint B.f B.x _ B.point))
    (he : (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.e.iso.hom = U.j.map)
    (hs : ∀ n, Function.Surjective (pointPullLinear (b.comp (projection B) (by simp)) n))
    (hg : Generated U B L) :
    ∃ V : Compared M t z (s + 1), ∃ l : StageLink U.A V.A, Follows U V l := by
  let π := RelativeMorphism.ofSimplex₀ L.p B.x U.A.x L.point
  have hover : (b.comp (projection B) (by simp) : PMap z B.x).comp π (by simp) = U.base := by
    apply RelativeMorphism.ext
    change (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.p = U.base.map
    rw [← L.e.over, ← Category.assoc, he]
    rfl
  refine ⟨⟨B, hb, b, hs, ?_⟩, L, he⟩
  refine joint_kernel_step π B.f B.point b ?_ hg
  intro n
  exact (congrArg (fun g : PMap z U.A.x => LinearMap.ker (pointPullLinear g n)) hover).trans <|
    (U.ker n).trans (projection_ker L n)

end HigherToposTheory.WielandTower.JointTower
