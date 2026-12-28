module

public import HigherToposTheory.Chapter7.WielandGridBoundaryData
public import HigherToposTheory.Chapter7.WielandNormalizedCochain

/-!
# Normalized cochains as weights on shuffles
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridBoundary

variable {X Y : SSet.{0}}

/-- Extend a normalized cochain by zero in every other degree. -/
theorem extend {n : ℕ} (c : NC (X ⊗ Y) n) : ∃ w : Weight X Y, w n = c.val :=
  ⟨Pi.single n c.val, Pi.single_eq_same _ _⟩

/-- Recover a normalized cochain when the shuffle degree is written differently. -/
theorem transport {m n : ℕ} (e : m = n) (w : Weight X Y) (c : NC (X ⊗ Y) n)
    (h : w n = c.val) : ∃ d : NC (X ⊗ Y) m, w m = d.val := by
  subst m
  exact ⟨c, h⟩

end HigherToposTheory.WielandTower.GridBoundary
