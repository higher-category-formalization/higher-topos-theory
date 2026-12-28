module

public import HigherToposTheory.Chapter7.WielandCochainSumBoundary
public import HigherToposTheory.Chapter7.WielandEMTranslate
public import HigherToposTheory.Chapter7.WielandPointCylinder
public import HigherToposTheory.Chapter7.WielandRelativeBoundaryLift

/-!
# Reflection of pointed homotopies by coboundary loops

For the tower in HTT Warning 7.2.2.31, the pointed homotopy class of a
cocycle is determined by the relative homotopy class of its loop one degree
higher. The comparison works for any pointed simplicial source.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- A homotopy of coboundary loops fixing both ends and the basepoint path
descends to a pointed homotopy of the original cocycles, even in degree zero. -/
theorem relCylinder_of_loopCoboundary {X : SSet.{0}} {m : ℕ} (x : X _⦋0⦌)
    (a b : X ⟶ EM m) (ha : a.app _ x = zeroVertex (ZMod 2) m)
    (hb : b.app _ x = zeroVertex (ZMod 2) m)
    (h : RelCylinder (loopSides x) (loopCoboundary a) (loopCoboundary b)) :
    RelCylinder (.ofSimplex x) a b := by
  obtain ⟨v, hv, h₀, h₁, hx⟩ := exists_coPath_lift_rel x a b ha h
  -- The two lifts of the same loop sum to a path of cocycles.
  obtain ⟨H, hH⟩ := exists_cycle_of_same_boundary v
    (coPath (b ≫ (cocycles (ZMod 2) m).ι)) hv
  apply relCylinder_iff_emZero_emAdd.mpr
  refine (relCylinder_ofSimplex_iff x _ _).mpr ⟨H, ?_, ?_, ?_⟩
  · apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, h₀, ι₀_coPath, coSum_self]
    rfl
  · apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, h₁, ι₁_coPath, coSum_cocycles]
  · have hz : (SSet.const x : Δ[1] ⟶ X) ≫ b ≫ (cocycles (ZMod 2) m).ι = coZero m := by
      rw [← Category.assoc, SSet.const_comp, hb]
      rfl
    have hb' : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ≫
        coPath (b ≫ (cocycles (ZMod 2) m).ι) = coZero m :=
      congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) (coPath_stationary _ _ hz)
    apply (cancel_mono (cocycles (ZMod 2) m).ι).mp
    rw [Category.assoc, hH, comp_coSum, hx, hb', coSum_self]
    rfl

end HigherToposTheory.WielandTower
