module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
public import HigherToposTheory.Chapter7.WielandCylinderAdd
public import HigherToposTheory.Chapter7.WielandRelativeComposition
public import HigherToposTheory.Chapter7.WielandRelativeLoopSum
public import HigherToposTheory.Chapter7.WielandRelativeSidesPoint

/-!
# Additivity of suspension on pointed unary operations

For HTT Warning 7.2.2.31, adding the two comparison cylinders keeps both
ends and the cylinder over the basepoint fixed.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A sum of unary operations suspends to the sum of their suspensions. -/
theorem UnarySuspends.add {n k : ℕ}
    {a a₂ : PointH (zeroVertex (ZMod 2) (n+1)) (k+1)}
    {b b₂ : PointH (zeroVertex (ZMod 2) n) k}
    (h : UnarySuspends a b) (h₂ : UnarySuspends a₂ b₂) :
    UnarySuspends (a + a₂) (b + b₂) := by
  obtain ⟨f, g, hf, hg, rfl, rfl, H⟩ := h
  obtain ⟨f₂, g₂, hf₂, hg₂, rfl, rfl, H₂⟩ := h₂
  refine ⟨emAdd f f₂, emAdd g g₂, emAdd_point hf hf₂, emAdd_point hg hg₂,
    pointRep_add _ f hf f₂ hf₂ _, pointRep_add _ g hg g₂ hg₂ _, ?_⟩
  have hs := relative_loopCoboundary_add (.ofSimplex (zeroVertex (ZMod 2) n)) g g₂
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hg]; rfl)
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hg₂]; rfl)
  rw [relativeSides_ofSimplex] at hs
  rw [comp_emAdd]
  exact (H.emAdd H₂).trans_kan hs.symm_kan

end HigherToposTheory.WielandTower
