module

public import HigherToposTheory.Chapter7.WielandComparisonData
public import HigherToposTheory.Chapter7.WielandProductNull

/-!
# Pointed nullity of the next attachment on the original target

For the tower in HTT Warning 7.2.2.31, the visible coordinates vanish by
restriction, including degree zero at the cutoff. Lower labels are zero
already on the mapping fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.NextComparison

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y Z : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (M : UnstableModule) (u : ℕ)
local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "E" => (fun i : Σ k, M.grade k => Sigma.fst i - (u + 1))
local notation "B" => shiftedModule (pointedSquares v) (u + 1) (pointedSquares_adem v)

/-- The comparison pulls the tracked attachment back to a pointed null map. -/
theorem null_on_target {G : M.Hom B} {q : F ⟶ gem E} {hq : q.app _ v = gemPoint _}
    (h : Tracks f x y hf M u G q hq) (z : Z _⦋0⦌) (j : PMap z v)
    (hv : Vanishes f x y hf M u z j G) :
    RelCylinder (.ofSimplex z) (j.map ≫ q) (SSet.const (gemPoint _)) := by
  have hj : j.map.app _ z = v := by
    simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z)
  refine relCylinder_gem_zero_of_pointRep z E (j.map ≫ q) ((congrArg (q.app _) hj).trans hq) ?_
  rintro ⟨k, a⟩
  rcases lt_or_ge k (u + 1) with hk | hk
  · apply (pointRep_eq_zero_iff _ _ _).2
    rw [Category.assoc, h.2 k a hk]
    exact RelCylinder.refl _ _
  · exact (congrArg (pointPullLinear j (k - (u + 1))) (h.1 k a hk)).trans (hv k a hk)

end HigherToposTheory.WielandTower.NextComparison
