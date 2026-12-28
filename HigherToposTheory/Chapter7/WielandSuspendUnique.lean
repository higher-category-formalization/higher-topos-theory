module

public import HigherToposTheory.Chapter7.WielandUnarySuspends
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandCylinderRestriction
import HigherToposTheory.Chapter7.WielandLoopReflection
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Uniqueness of suspension on pointed unary operations

For HTT Warning 7.2.2.31, the universal loop sends both ends and the
basepoint path to zero. Thus a change of upper representative preserves
the relative homotopy class used to recover the lower operation.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A pointed unary class determines at most one suspended class, even when
the lower operation takes values in degree zero. -/
theorem UnarySuspends.unique {n k : ℕ}
    {a : PointH (zeroVertex (ZMod 2) (n+1)) (k+1)}
    {b b₂ : PointH (zeroVertex (ZMod 2) n) k}
    (h : UnarySuspends a b) (h₂ : UnarySuspends a b₂) : b = b₂ := by
  obtain ⟨f, g, hf, hg, ha, hb, H⟩ := h
  obtain ⟨f₂, g₂, hf₂, hg₂, ha₂, hb₂, H₂⟩ := h₂
  have hff := pointRep_rel_of_eq _ f f₂ hf hf₂ (ha.trans ha₂.symm)
  have hloop := isLoopAt_loopCoboundary (zeroVertex (ZMod 2) n) (𝟙 (EM n)) rfl
  have hrel := hff.precomp_pointed _ _ ((isLoopAt_iff _ _ _).mp hloop)
  have hgg := relCylinder_of_loopCoboundary _ g g₂ hg hg₂
    (H.symm_trans_kan (hrel.trans_kan H₂))
  obtain ⟨K⟩ := (RelCylinder.iff_homotopy (RelativeMorphism.ofSimplex₀ g _ _ hg)
    (RelativeMorphism.ofSimplex₀ g₂ _ _ hg₂)).mp hgg
  exact hb.symm.trans (K.eq.trans hb₂)

end HigherToposTheory.WielandTower
