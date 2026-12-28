module

public import HigherToposTheory.Chapter7.WielandUnaryFirstSquare
import HigherToposTheory.Chapter7.WielandSingleBit

/-!
# Pointed classes one degree above the generator

For HTT Warning 7.2.2.31, the single-bit bound on cocycles gives the same
bound on pointed classes without choosing a normalization for the zero class.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Any nonzero pointed class one degree above the generator is unique. -/
theorem bit_alternative {n : ℕ} (a b : PointH (zeroVertex (ZMod 2) n) (n + 1))
    (hb : b ≠ 0) : a = 0 ∨ a = b := by
  generalize (0 : PointH (zeroVertex (ZMod 2) n) (n + 1)) = c at hb ⊢
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  obtain ⟨h, rfl⟩ := c.eq_homotopyClass
  let bit := fun u : EM n ⟶ EM (n + 1) => profileEval u (pairProfile 0 2)
  have two : ∀ x y z : ZMod 2, y ≠ z → x = z ∨ x = y := by decide
  have hgh : bit g.map ≠ bit h.map := by
    intro e
    have eq : g = h := RelativeMorphism.ext (single_bit_injective n e)
    exact hb (by rw [eq])
  rcases two (bit f.map) _ _ hgh with e | e
  · have eq : f = h := RelativeMorphism.ext (single_bit_injective n e)
    exact Or.inl (by rw [eq])
  · have eq : f = g := RelativeMorphism.ext (single_bit_injective n e)
    exact Or.inr (by rw [eq])

end HigherToposTheory.WielandTower
