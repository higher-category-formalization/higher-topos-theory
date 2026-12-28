module

public import HigherToposTheory.Chapter7.WielandTranslationDefect

/-!
# Evaluating the translation defect

On a simplex of the cochain degree, the defect sums the values on the
two successive translations and their composite.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- The normalized cochain associated to the zero map vanishes on every simplex. -/
theorem nc_coZero_val {X : SSet.{0}} (j : ℕ) (a : X _⦋j⦌) :
    (ncEquiv _ j (coZero (X := X) j)).val a = 0 := rfl

/-- Evaluate the three terms of the translation defect at a pair of cocycles. -/
theorem nc_translationDefect {n j : ℕ} (v : C n ⊗ EM n ⟶ C j)
    (x : (C n) _⦋j⦌) (c d : (EM n) _⦋j⦌) :
    (ncEquiv _ j (translationDefect v)).val ((x, c), d) =
      (ncEquiv _ j v).val (x, c) + (ncEquiv _ j v).val ((shiftCo n).app _ (x, c), d) +
        (ncEquiv _ j v).val (x, (cycleSum n).app _ (c, d)) := rfl

end HigherToposTheory.WielandTower
