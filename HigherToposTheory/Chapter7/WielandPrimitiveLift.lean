module

public import HigherToposTheory.Chapter7.WielandSuspendLift
public import HigherToposTheory.Chapter7.WielandSuspendedAdditive

/-!
# Sums of square words are primitive

For HTT Warning 7.2.2.31, lifting a sum of square words through suspension
gives additivity on every pointed input. The two projections give the
primitive class needed in the induction on the generator degree.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2)
variable {n k : ℕ} {a : PointH (z n) k}

/-- A sum of square words preserves addition on every pointed test object. -/
theorem UnarySquareSpan.additive (h : UnarySquareSpan n k a) : UnaryAdditive a := by
  obtain ⟨_, _, hs⟩ := h.lift
  exact hs.additive

/-- Testing additivity on the universal pair shows that the sum is primitive. -/
theorem UnarySquareSpan.primitive (h : UnarySquareSpan n k a) : UnaryPrimitive a :=
  h.additive (X := EM n ⊗ EM n) (z n, z n) (fst _ _) (snd _ _) rfl rfl

end HigherToposTheory.WielandTower
