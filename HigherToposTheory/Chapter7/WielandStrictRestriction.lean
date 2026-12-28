module

public import HigherToposTheory.Chapter7.WielandComparisonComposite
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Restriction along a strict lift

For the initial comparison in HTT Warning 7.2.2.31, pulling a class back
to the fiber and then along the lift gives its original restriction.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialEilenbergMacLane

/-- A strictly commuting triangle induces the reverse triangle on shifted pointed classes. -/
theorem strict_restriction {X V Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (b : PMap z v) (j : PMap z x) (h : b.map ≫ π.map = j.map)
    (t : ℕ) (hx : (pointedSquares x).Adem) (hv : (pointedSquares v).Adem)
    (hz : (pointedSquares z).Adem) :
    ∀ k a, (shiftedPullback b t hz hv).map k ((shiftedPullback π t hv hx).map k a) =
      (shiftedPullback j t hz hx).map k a := by
  have e : (b.comp π (by simp) : PMap z x) = j := RelativeMorphism.ext h
  subst j
  intro k a
  funext hk
  exact DFunLike.congr_fun (pointPullLinear_comp π b (k - t)).symm (a hk)

end HigherToposTheory.WielandTower
