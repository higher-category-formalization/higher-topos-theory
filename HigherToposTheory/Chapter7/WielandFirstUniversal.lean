module

public import HigherToposTheory.Chapter7.WielandHigherAdem
public import HigherToposTheory.Chapter7.WielandFirstRelative
import HigherToposTheory.Chapter7.WielandFirstCoefficient

/-!
# First-index Adem relations on universal classes

The relative relation descends to the universal class on each representing
space. Only tests with left index at least two remain.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod SimplicialEilenbergMacLane

/-- Every first-index test in the unstable range holds. -/
theorem universalAdem_one (b n : ℕ) (hb : 0 < b) (hn : b ≤ n) : UniversalAdem 1 b n := by
  apply (universalAdem_one_iff hb).2
  apply Quotient.sound
  exact (RelCylinder.iff_homotopy (RelativeMorphism.botEquiv.symm _)
    (RelativeMorphism.botEquiv.symm _)).mp
      (sqOne_relative hn ⊥ (𝟙 (EM n)) (Subsingleton.elim _ _))

/-- It suffices to check the higher left indices on the universal classes. -/
theorem remainingAdem_iff_two_le :
    RemainingAdem ↔ ∀ a b n : ℕ, 2 ≤ a → a < 2 * b → 2 ≤ b → b ≤ n → UniversalAdem a b n :=
  remainingAdem_iff_higher universalAdem_one

end HigherToposTheory.WielandTower
