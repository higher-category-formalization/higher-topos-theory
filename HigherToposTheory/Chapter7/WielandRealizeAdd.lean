module

public import HigherToposTheory.Chapter7.WielandCylinderAdd
public import HigherToposTheory.Chapter7.WielandLoopCoordinateAdd
public import HigherToposTheory.Chapter7.WielandValueAdd

/-!
# Realizing sums on shifted cocycle products

For the addition step of free unstable module induction in HTT Warning 7.2.2.31,
add the two realizing maps and their loop homotopies on the same cylinder.
The sum remains fixed at both ends and along the basepoint.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- Addition of pointed cocycle maps realizes the sum in each grade, at every shift. -/
theorem Realizes.add {ι : Type} {d : ι → ℕ} {t k : ℕ} {v w : (freeOn d).grade k}
    {f g : gem (fun i => d i - t) ⟶ EM (k - t)}
    (h : Realizes d t k v f) (h2 : Realizes d t k w g) :
    Realizes d t k (v + w) (emAdd f g) where
  point := emAdd_point h.point h2.point
  coeff a := by
    rw [comp_emAdd, evalAlt_emAdd, h.coeff, h2.coeff, opValue_add]
  loops a := by
    rw [comp_emAdd, ← cyclicLoopCoordinate_add _ _ _ _ (loopValue_add d t k v w a)]
    exact (h.loops a).emAdd (h2.loops a)

end HigherToposTheory.WielandTower
