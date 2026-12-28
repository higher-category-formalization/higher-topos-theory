module

public import HigherToposTheory.Chapter7.WielandComparisonComposite

/-!
# Propagation of the comparison kernel

For HTT Warning 7.2.2.31, the kernel equality in Miller (1.6) passes to the
next stage if every class restricts to a base class on the next fiber.
-/

@[expose] public noncomputable section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X V W Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {w : W _⦋0⦌} {z : Z _⦋0⦌}

/-- If comparison detects vanishing on classes from the base, it also detects
vanishing on the image of the next projection in every degree. -/
theorem kernel_step (π : PMap v x) (q : PMap w v) (j : PMap z w)
    (hprev : ∀ n, LinearMap.ker (pointPullLinear
      ((j.comp q (by simp) : PMap z v).comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n))
    (hbase : ∀ n (a : PointH v n), ∃ b : PointH x n,
      pointPullLinear q n a = pointPullLinear q n (pointPullLinear π n b)) :
    ∀ n, LinearMap.ker (pointPullLinear (j.comp q (by simp)) n) =
      LinearMap.ker (pointPullLinear q n) := by
  intro n
  rw [pointPullLinear_comp]
  refine le_antisymm ?_ (LinearMap.ker_le_ker_comp _ _)
  intro a ha
  obtain ⟨b, hab⟩ := hbase n a
  rw [LinearMap.mem_ker, LinearMap.comp_apply, hab] at ha
  have hb : pointPullLinear π n b = 0 := by
    rw [← LinearMap.mem_ker, ← hprev n, LinearMap.mem_ker, pointPullLinear_comp,
      pointPullLinear_comp]
    exact ha
  rw [LinearMap.mem_ker, hab, hb, map_zero]

end HigherToposTheory.WielandTower
