module

public import HigherToposTheory.Chapter7.WielandCorrectionPull
public import HigherToposTheory.Chapter7.WielandPointTransport
public import HigherToposTheory.Chapter7.WielandSquareDiscrepancy

/-!
# Transport of corrected squares

For HTT Warning 7.2.2.31, a square relation on upper pointed classes determines
the corresponding relation on corrected fiber classes modulo base pullbacks.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane AdditiveAttachment

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf

/-- Transport the upper and lower squares to the degrees of the chosen representatives. -/
theorem corrected_square_transport (i n m : ℕ) (e : n + i = m)
    {g : Y ⟶ EM (n + 1)} {c : F ⟶ EM n} {r : Y ⟶ EM (m + 1)} {b : F ⟶ EM m}
    (hc : Corrected f x y hf g c) (hb : Corrected f x y hf r b)
    (hg : g.app _ y = zeroVertex (ZMod 2) _)
    (hr : r.app _ y = zeroVertex (ZMod 2) _)
    (he : pointRep y r hr = cast (congrArg (PointH y) (show n + 1 + i = m + 1 by omega))
      (pointSq y i (n + 1) (pointRep y g hg))) :
    pointRep v b hb.1 - cast (congrArg (PointH v) e) (pointSq v i n (pointRep v c hc.1)) ∈
      LinearMap.range (basePull f x y hf m) := by
  subst m
  have h := Nat.add_right_comm n 1 i
  have hs := pointRep_sq_point y g hg i _ h
  refine corrected_square_defect i hc hb hg hr hs (he.trans ?_)
  refine Eq.trans ?_ (pointRep_sq y g hg i _ h hs).symm
  have transport (j : ℕ) (hj : n + 1 + i = j) (a : PointH y (n + 1 + i)) :
      cast (congrArg (PointH y) hj) a = (hj ▸ a : PointH y j) := by
    subst j
    rfl
  exact transport _ h _

end HigherToposTheory.WielandTower
