module

public import HigherToposTheory.Chapter7.WielandShiftNaturality

/-!
# Integrating a cochain along translation coordinates

The coordinates need only commute with degeneracies to pull back a normalized
cochain. The strict translation identity is used later to compute its difference.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Evaluate on the chosen translation coordinates and represent the resulting
normalized cochain by a simplicial map. -/
theorem exists_shift_integral {n j : ℕ}
    (s : DegeneracySection (coboundaryToCocycles (ZMod 2) n))
    (v : C n ⊗ EM n ⟶ C j) :
    ∃ p : C n ⟶ C j, ∀ x : (C n) _⦋j⦌,
      (ncEquiv _ j p).val x = (ncEquiv _ j v).val (shiftPair s _ x) := by
  let φ : NC (C n) j := ⟨fun x ↦ (ncEquiv _ j v).val (shiftPair s _ x), by
    intro k y α hα
    change (ncEquiv _ j v).val (shiftPair s _ ((C n).map α.op y)) = 0
    have he : ¬ Mono (factorThruImage α) := by
      intro h
      apply hα
      rw [← image.fac α]
      infer_instance
    rw [← image.fac α, op_comp, Functor.map_comp_apply, shiftPair_map]
    exact (ncEquiv _ j v).property _ _ _ he⟩
  refine ⟨(ncEquiv _ j).symm φ, fun x ↦ ?_⟩
  rw [Equiv.apply_symm_apply]

end HigherToposTheory.WielandTower
