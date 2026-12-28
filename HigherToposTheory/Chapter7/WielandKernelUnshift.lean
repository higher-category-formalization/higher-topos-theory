module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Recovering the pointed comparison kernel after a shift

For HTT Warning 7.2.2.31, the kernel condition of Miller (1.6) can be
tested on the shifted projection image independently of surjectivity.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Restriction along the lift detects zero on the shifted projection image
exactly when the composite and the projection have equal pointed kernels. -/
theorem kernel_unshift {X V Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (b : PMap z v) (t : ℕ)
    (hx : (pointedSquares x).Adem) (hv : (pointedSquares v).Adem)
    (hz : (pointedSquares z).Adem) :
    (∀ n, LinearMap.ker (pointPullLinear (b.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n)) ↔
    ∀ k a, (shiftedPullback b t hz hv).map k ((shiftedPullback π t hv hx).map k a) = 0 →
      (shiftedPullback π t hv hx).map k a = 0 := by
  constructor
  · intro hker k a ha
    funext h
    have e := hker (k - t)
    rw [pointPullLinear_comp] at e
    exact LinearMap.mem_ker.mp (e.le (LinearMap.mem_ker.mpr (congrFun ha h)))
  · intro h n
    rw [pointPullLinear_comp, ← Nat.add_sub_cancel n t]
    refine le_antisymm ?_ (LinearMap.ker_le_ker_comp _ _)
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    exact congrFun (h (n + t) (fun _ => a) (funext fun _ => ha)) (Nat.le_add_left t n)

end HigherToposTheory.WielandTower
