module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
import HigherToposTheory.Chapter7.WielandLoopReduction

/-!
# Existence of suspension for pointed unary operations

For HTT Warning 7.2.2.31, evaluate a pointed representative on the universal
loop and reduce the resulting loop relative to both ends and the basepoint.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Every pointed unary class in the upper degree has a suspension. -/
theorem unary_suspends_exists {n k : ℕ}
    (a : PointH (zeroVertex (ZMod 2) (n + 1)) (k + 1)) :
    ∃ b, UnarySuspends a b := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  have hf : f.map.app _ (zeroVertex (ZMod 2) (n + 1)) = zeroVertex (ZMod 2) (k + 1) := by
    simpa using f.map_eq_of_mem _ (Subcomplex.mem_ofSimplex_obj _)
  have h := isLoopAt_loopCoboundary (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl
  obtain ⟨g, hg, hrel⟩ := exists_loopCoboundary (zeroVertex (ZMod 2) n)
    (loopCoboundary (𝟙 (EM n)) ≫ f.map) (by
      rw [isLoopAt_iff, ← Category.assoc, (isLoopAt_iff _ _ _).mp h, SSet.const_comp, hf])
  exact ⟨pointRep _ g hg, f.map, g, hf, hg, rfl, rfl, hrel⟩

/-- The fundamental class suspends to the fundamental class one degree lower. -/
theorem unary_suspends_fundamental (n : ℕ) :
    UnarySuspends (pointRep (zeroVertex (ZMod 2) (n + 1)) (𝟙 (EM (n + 1))) rfl)
      (pointRep (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl) := by
  refine ⟨𝟙 _, 𝟙 _, rfl, rfl, rfl, rfl, ?_⟩
  rw [Category.comp_id]
  exact RelCylinder.refl _ _

/-- The constant zero representatives give the zero suspension in every degree. -/
theorem unary_suspends_zero (n k : ℕ) : UnarySuspends (n := n) (k := k) 0 0 := by
  refine ⟨emZero (k + 1), emZero k, rfl, rfl, pointRep_zero _ _, pointRep_zero _ _, ?_⟩
  rw [comp_emZero, loopCoboundary_emZero]
  exact RelCylinder.refl _ _

end HigherToposTheory.WielandTower
