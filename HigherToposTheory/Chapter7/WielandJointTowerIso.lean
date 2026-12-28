module

public import HigherToposTheory.Chapter7.WielandJointTowerData
import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# The projection kernel of a Wieland stage link
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The pointed identification of the successor with the mapping fiber preserves
the kernel of pullback from the preceding stage in every degree. -/
theorem projection_ker {M : UnstableModule} {t s : ℕ}
    {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)}
    (L : StageLink A B) (n : ℕ) :
    LinearMap.ker (pointPullLinear (projection A) n) =
      LinearMap.ker (pointPullLinear (RelativeMorphism.ofSimplex₀ L.p B.x A.x L.point) n) := by
  let p := RelativeMorphism.ofSimplex₀ L.p B.x A.x L.point
  let e := RelativeMorphism.ofSimplex₀ L.e.iso.hom B.x _ L.e.point
  have hi : L.e.iso.inv.app _ (fiberPoint A.f A.x _ A.point) = B.x := by
    rw [← L.e.point, L.e.iso.hom_inv_id_app_apply]
  let i := RelativeMorphism.ofSimplex₀ L.e.iso.inv _ B.x hi
  have he : e.comp (projection A) (by simp) = p := RelativeMorphism.ext L.e.over
  have hinv : i.comp p (by simp) = projection A :=
    RelativeMorphism.ext ((L.e.iso.inv_comp_eq).mpr L.e.over.symm)
  change _ = LinearMap.ker (pointPullLinear p n)
  apply le_antisymm
  · rw [← he, pointPullLinear_comp]
    exact LinearMap.ker_le_ker_comp _ _
  · rw [← hinv, pointPullLinear_comp]
    exact LinearMap.ker_le_ker_comp _ _

end HigherToposTheory.WielandTower.JointTower
