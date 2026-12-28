module

public import HigherToposTheory.Chapter7.WielandUnarySuspension
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCylinderRestriction
import HigherToposTheory.Chapter7.WielandDoubleLoopTransport

/-!
# Detecting the kernel of unary suspension

For HTT Warning 7.2.2.31, a pointed operation suspends to zero exactly when
its value on the universal loop contracts relative to both ends and the
basepoint path. This lets a contraction of a cup product certify vanishing.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {n k : ℕ} (f : EM (n+1) ⟶ EM (k+1))
    (hf : f.app _ (zeroVertex (ZMod 2) (n+1)) = zeroVertex (ZMod 2) (k+1))

/-- A relative contraction on the universal loop gives the zero suspension. -/
theorem unarySuspension_of_null
    (h : RelCylinder (loopSides (zeroVertex (ZMod 2) n)) (emZero (k+1))
      (loopCoboundary (𝟙 (EM n)) ≫ f)) : unarySuspension n k (pointRep _ f hf) = 0 := by
  refine (unarySuspension_eq_iff _ _).mpr ⟨f, emZero k, hf, rfl, rfl, pointRep_zero _ _, ?_⟩
  rw [loopCoboundary_emZero]
  exact h.symm_kan

/-- Vanishing gives a relative contraction for the specified representative. -/
theorem null_of_unarySuspension
    (h : unarySuspension n k (pointRep _ f hf) = 0) :
    RelCylinder (loopSides (zeroVertex (ZMod 2) n)) (emZero (k+1))
      (loopCoboundary (𝟙 (EM n)) ≫ f) := by
  obtain ⟨u, g, hu, hg, eu, eg, H⟩ := (unarySuspension_eq_iff _ _).mp h
  have hloop := isLoopAt_loopCoboundary (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl
  have upper := (pointRep_rel_of_eq _ u f hu hf eu).precomp_pointed _ _
    ((isLoopAt_iff _ _ _).mp hloop)
  have lower := ((pointRep_eq_zero_iff _ g hg).mp eg).loopCoboundary_relative
  rw [relativeSides_ofSimplex, loopCoboundary_emZero] at lower
  exact (H.trans_kan lower).symm_trans_kan upper

end HigherToposTheory.WielandTower
