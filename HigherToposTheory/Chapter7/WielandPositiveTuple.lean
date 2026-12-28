module

public import Mathlib.Data.ZMod.Basic

/-!
# Positive coordinates for maps from the pointed cyclic nerve
-/

@[expose] public section

namespace HigherToposTheory.WielandTower

/-- A coefficient for each generator, forced to vanish in degree zero by pointedness. -/
abbrev PositiveTuple {ι : Type} (d : ι → ℕ) :=
  ∀ i, {a : ZMod 2 // d i = 0 → a = 0}

end HigherToposTheory.WielandTower
