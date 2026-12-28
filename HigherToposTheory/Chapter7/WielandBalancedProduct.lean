module

public import HigherToposTheory.Chapter7.WielandFundamentalSquare
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandUnaryDiagonal

/-!
# Balanced products of unary classes

For HTT Warning 7.2.2.31, a product in bidegree `(n, n)` on `EM n`
can be nonzero only when both pointed representatives are the identity.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A balanced product is zero or the top square of the fundamental class,
including for the discrete space `EM 0`. -/
theorem balanced_product {n : ℕ} (f g : EM n ⟶ EM n)
    (hf : f.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) n)
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) n)
    (hc : (cupKCocycles f g).app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) (n + n)) :
    pointRep (zeroVertex (ZMod 2) n) (cupKCocycles f g) hc = 0 ∨
      pointRep (zeroVertex (ZMod 2) n) (cupKCocycles f g) hc = fundamentalSquare n := by
  have classify (u : EM n ⟶ EM n)
      (hu : u.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) n) :
      u = emZero n ∨ u = 𝟙 (EM n) :=
    unary_diagonal (RelativeMorphism.ofSimplex₀ u _ _ hu)
  revert hc
  rcases classify f hf with rfl | rfl
  · rw [cup_zero_left]
    exact fun _ => Or.inl (pointRep_zero _ _)
  rcases classify g hg with rfl | rfl
  · rw [cup_zero_right]
    exact fun _ => Or.inl (pointRep_zero _ _)
  exact fun hc => Or.inr (cup_diagonal _ (𝟙 (EM n)) rfl hc)

end HigherToposTheory.WielandTower
