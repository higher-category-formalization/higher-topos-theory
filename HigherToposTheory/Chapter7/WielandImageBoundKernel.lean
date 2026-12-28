module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandImageBoundCount

/-!
# Detecting the restriction kernel by counting classes

For the tower comparison in HTT Warning 7.2.2.31, the image bound says
that the comparison distinguishes restricted classes. By linearity it
suffices to detect when a restricted class is zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

variable {V W Z : SSet.{0}} {v : V _⦋0⦌} {w : W _⦋0⦌} {z : Z _⦋0⦌}

/-- For a surjective comparison with finite target, the restriction image
embeds into the target exactly when the comparison preserves its kernel. -/
theorem small_iff_ker (q : PMap w v) (j : PMap z w) (n : ℕ) [Finite (PointH z n)]
    (hs : Function.Surjective (pointPullLinear (j.comp q (by simp)) n)) :
    Small (pointPullLinear q n) (PointH z n) ↔
      LinearMap.ker (pointPullLinear (j.comp q (by simp)) n) =
        LinearMap.ker (pointPullLinear q n) := by
  rw [pointPullLinear_comp] at hs ⊢
  rw [small_iff (pointPullLinear q n) (pointPullLinear j n) hs]
  constructor
  · intro h
    refine le_antisymm ?_ (LinearMap.ker_le_ker_comp _ _)
    intro a ha
    rw [LinearMap.mem_ker, LinearMap.comp_apply] at ha
    rw [LinearMap.mem_ker, h a 0 (by rw [map_zero, map_zero, ha]), map_zero]
  · intro hk a b hab
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ← hk, LinearMap.mem_ker,
      map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hab, sub_self]

end HigherToposTheory.WielandTower.ImageBound
