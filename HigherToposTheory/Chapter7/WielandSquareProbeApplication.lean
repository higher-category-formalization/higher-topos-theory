module

public import HigherToposTheory.Chapter7.WielandSquareProbeBoundary
public import HigherToposTheory.Chapter7.WielandSquareProbeEvaluate
public import HigherToposTheory.Chapter7.WielandSeedCupProduct
import HigherToposTheory.Chapter7.WielandCycleLinear

/-!
# Detection on the product of two spherical simplices

For HTT Warning 7.2.2.31, the six shuffles define one functional reading
both orders of the external product. Unequal scalar evaluations therefore
distinguish the pointed classes before any choice of tower.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

open SimplicialEilenbergMacLane SimplicialSteenrod SeedCup

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {u : X _⦋2⦌} {v : Y _⦋2⦌}

/-- The same cycle distinguishes the two orders even for different input spaces. -/
theorem distinguish (hu : Spherical x u) (hv : Spherical y v)
    (a d : X ⟶ EM 2) (b c : Y ⟶ EM 2)
    (ha : a.app _ x = zeroVertex (ZMod 2) 2) (hd : d.app _ x = zeroVertex (ZMod 2) 2)
    (hb : b.app _ y = zeroVertex (ZMod 2) 2) (hc : c.app _ y = zeroVertex (ZMod 2) 2)
    (hne : emEval a u * emEval b v ≠ emEval c v * emEval d u) :
    product (pointRep (X := X ⊗ Y) ⟨x, y⟩ (fst X Y ≫ a) ha)
      (pointRep (X := X ⊗ Y) ⟨x, y⟩ (snd X Y ≫ b) hb) ≠
    product (pointRep (X := X ⊗ Y) ⟨x, y⟩ (snd X Y ≫ c) hc)
      (pointRep (X := X ⊗ Y) ⟨x, y⟩ (fst X Y ≫ d) hd) := by
  let w : (X ⊗ Y) _⦋0⦌ := ⟨x, y⟩
  obtain ⟨L, hL⟩ := exists_cycle_linear w (shuffle u v) (boundary hu hv)
  intro he
  have hp := cup_point w (fst X Y ≫ a) (snd X Y ≫ b) ha hb
  have hq := cup_point w (snd X Y ≫ c) (fst X Y ≫ d) hc hd
  apply hne
  exact (eval_left a b u v).symm.trans (((hL _ hp).symm.trans
    (congrArg L (((product_rep w _ _ ha hb hp).symm.trans he).trans
      (product_rep w _ _ hc hd hq)))).trans ((hL _ hq).trans (eval_right c d u v)))

end HigherToposTheory.WielandTower.SquareProbe
