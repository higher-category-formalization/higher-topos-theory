module

public import HigherToposTheory.Chapter7.WielandCupAnnihilation
public import HigherToposTheory.Chapter7.WielandCupDiagonal
public import HigherToposTheory.Chapter7.WielandOneCupDouble
public import HigherToposTheory.Chapter7.WielandUnarySuspends

/-!
# Iterated top squares of the degree-one fundamental class

For HTT Warning 7.2.2.31, we choose cup squares as representatives at each
doubling so that the consecutive-edge test applies to the resulting maps.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- In power-of-two degrees the square span contains a class represented by a map
taking value one on every simplex whose consecutive edges all have value one. -/
theorem one_square_word (k : ℕ) (hk : ∃ r : ℕ, k = 2 ^ r) :
    ∃ (f : EM 1 ⟶ EM k) (hf : f.app _ (zeroVertex (ZMod 2) 1) = zeroVertex (ZMod 2) k),
      UnarySquareSpan 1 k (pointRep _ f hf) ∧
      ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
        (f.app _ x).1.1 (𝟙 _) = 1 := by
  obtain ⟨r, rfl⟩ := hk
  induction r with
  | zero =>
    rw [pow_zero]
    refine ⟨𝟙 (EM 1), rfl, .fundamental, ?_⟩
    intro x h
    change x.1.1 (𝟙 _) = 1
    simpa only [SimplexCategory.mkOfSucc_eq_id] using h 0
  | succ r ih =>
    rw [pow_succ, mul_two]
    obtain ⟨f, hf, hs, he⟩ := ih
    have hc := cup_point _ f f hf hf
    refine ⟨cupKCocycles f f, hc, ?_, one_cup_double f he⟩
    rw [cup_diagonal _ f hf hc]
    exact .square _ hs

end HigherToposTheory.WielandTower
