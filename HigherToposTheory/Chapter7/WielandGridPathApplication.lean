module

public import HigherToposTheory.Chapter7.WielandGridPathFlip
public import HigherToposTheory.Chapter7.WielandGridPathTurn
public import HigherToposTheory.Chapter7.WielandGridPathReplace
public import HigherToposTheory.Chapter7.WielandGridPathSimplex
public import HigherToposTheory.Chapter7.WielandGridPathExtreme
public import HigherToposTheory.Chapter7.WielandGridPathBack

/-!
# Unpaired shuffle faces miss a vertex

If both coordinates at the marked vertex occur elsewhere, the path turns
at that vertex. The other route around the unit square then gives a partner.
-/

public section

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

/-- Deletion of a fixed vertex omits its value in at least one projection. -/
theorem missing (a : Grid p q) (i : Fin (p + q + 1)) (h : flip a i = a) :
    (∀ j, j ≠ i → a.L j ≠ a.L i) ∨ (∀ j, j ≠ i → a.R j ≠ a.R i) := by
  by_contra! hn
  obtain ⟨j, k, hj, hk, hl, hr⟩ := turn a i hn.1 hn.2
  obtain ⟨b, hb, hne⟩ := other a i j k hj hk hl hr
  exact hne (fixed a i h b hb)

end HigherToposTheory.WielandTower.GridPath
