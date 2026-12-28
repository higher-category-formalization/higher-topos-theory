module

public import HigherToposTheory.Chapter7.WielandTranslationDefect
public import HigherToposTheory.Chapter7.WielandShiftNaturality

/-!
# Integrating a cochain on two successive translations

Inserting the chosen translation coordinates preserves degeneracies in the
product. Coherence is needed only to compute the defect of the integral.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Insert the translation coordinates of the first input and retain the second
cocycle to obtain a normalized cochain on the product. -/
theorem exists_pair_integral {n j : ℕ}
    (s : DegeneracySection (coboundaryToCocycles (ZMod 2) n))
    (w : (C n ⊗ EM n) ⊗ EM n ⟶ C j) :
    ∃ q : C n ⊗ EM n ⟶ C j, ∀ (x : (C n) _⦋j⦌) (c : (EM n) _⦋j⦌),
      (ncEquiv _ j q).val (x, c) = (ncEquiv _ j w).val (shiftPair s _ x, c) := by
  let φ : NC (C n ⊗ EM n) j :=
    ⟨fun p ↦ (ncEquiv _ j w).val (shiftPair s _ p.1, p.2), by
      intro k y α hα
      change (ncEquiv _ j w).val
        (shiftPair s _ ((C n).map α.op y.1), (EM n).map α.op y.2) = 0
      have he : ¬ Mono (factorThruImage α) := by
        intro h
        apply hα
        rw [← image.fac α]
        infer_instance
      rw [← image.fac α, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, shiftPair_map]
      exact (ncEquiv _ j w).property _
        (shiftPair s _ ((C n).map (image.ι α).op y.1), (EM n).map (image.ι α).op y.2) _ he⟩
  refine ⟨(ncEquiv _ j).symm φ, fun x c ↦ ?_⟩
  rw [Equiv.apply_symm_apply]

end HigherToposTheory.WielandTower
